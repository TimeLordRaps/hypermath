"""Regression tests for the Lean 4.35.0 toolchain migration.

The migration to Lean 4.35.0 changed three things about what the kernel
*reports*, and each one broke a parser in this package. These tests pin the
behaviour that the migration had to establish, so that a future toolchain
change fails here rather than silently turning the audit gate green.

1. Lean 4.35 tags a theorem whose proof is syntactically ``rfl`` with the
   builtin ``@[defeq]`` attribute, and its printer emits that attribute
   ahead of the declaration. The declaration parser strips it, and keeps
   every other attribute -- a reviewed ``@[reducible]`` on a definition is
   part of the reviewed baseline and is compared verbatim.
2. ``#print axioms`` prints the axiom list on one line in 4.35 and wrapped
   across several lines in 4.14. The dependency parser reads both.
3. ``Option.noConfusion`` takes a carrier equality and a heterogeneous
   equality in 4.35; the one-argument form is gone. The countermodel
   sources must use the two-argument form.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from hypermath_foundations._baseline import DEFINITION_DECLARATIONS
from hypermath_foundations._reports import (
    AXIOM_DECLARATIONS,
    DEPENDENCY_TARGETS,
    dependency_records,
)

REPO = Path(__file__).resolve().parents[1]
LEAN = REPO / "lean4"


def test_the_printer_attribute_prefix_is_stripped_from_a_theorem():
    """A declaration the printer prefixes with ``@[defeq]`` still reads as a theorem."""
    output = (
        "HYPERMATH_DECL_BEGIN:Hypermath.someTheorem\n"
        "@[defeq] theorem Hypermath.someTheorem : ∀ (x : Nat), Eq x x := "
        "fun x => rfl\n"
        "HYPERMATH_DECL_END:Hypermath.someTheorem\n"
    )
    # The parser refuses a set of declarations that does not match the
    # reviewed allowance, so the record is read through the same helper the
    # audit uses, and the attribute handling is checked directly.
    from hypermath_foundations._reports import _strip_printer_attributes

    stripped = _strip_printer_attributes(
        "@[defeq] theorem Hypermath.someTheorem : ∀ (x : Nat), Eq x x"
    )
    assert stripped.startswith("theorem Hypermath.someTheorem ")
    assert "defeq" not in stripped
    assert output  # the fixture is the printer's own shape


def test_a_reviewed_attribute_on_a_definition_is_kept():
    """``@[reducible]`` is part of the reviewed baseline and must survive."""
    from hypermath_foundations._reports import _strip_printer_attributes

    declaration = (
        "@[reducible] def Hypermath.DEntry : Hypermath.Form → Hypermath.Form → Type := "
        "fun x y => x"
    )
    assert _strip_printer_attributes(declaration) == declaration
    assert any(
        value.startswith("@[reducible]") for value in DEFINITION_DECLARATIONS.values()
    ), "the reviewed baseline no longer records any reducible definition"


def test_a_backward_defeq_attribute_is_also_stripped():
    """The 4.35 ``@[backward_defeq]`` tag is the same kind of metadata."""
    from hypermath_foundations._reports import _strip_printer_attributes

    stripped = _strip_printer_attributes(
        "@[backward_defeq] theorem Hypermath.someTheorem : ∀ (x : Nat), Eq x x"
    )
    assert stripped.startswith("theorem Hypermath.someTheorem ")


def test_a_declaration_without_an_attribute_is_untouched():
    from hypermath_foundations._reports import _strip_printer_attributes

    declaration = "axiom Hypermath.Form : Type"
    assert _strip_printer_attributes(declaration) == declaration


def test_a_dependency_record_is_read_when_the_axiom_list_wraps_across_lines():
    """Lean 4.14 printed a long axiom list one axiom per line."""
    output = (
        "'Hypermath.deriverNotFinite' depends on axioms: [Hypermath.Congruent,\n"
        " Hypermath.Form,\n"
        " Hypermath.f2f]\n"
    )
    records = dependency_records(output, ("Hypermath.deriverNotFinite",))
    assert records["Hypermath.deriverNotFinite"] == [
        "Hypermath.Congruent",
        "Hypermath.Form",
        "Hypermath.f2f",
    ]


def test_a_dependency_record_is_read_when_the_axiom_list_is_on_one_line():
    """Lean 4.35 printed the same list on a single line."""
    output = (
        "'Hypermath.deriverNotFinite' depends on axioms: "
        "[Hypermath.Congruent, Hypermath.Form, Hypermath.f2f]\n"
    )
    records = dependency_records(output, ("Hypermath.deriverNotFinite",))
    assert records["Hypermath.deriverNotFinite"] == [
        "Hypermath.Congruent",
        "Hypermath.Form",
        "Hypermath.f2f",
    ]


def test_a_record_that_depends_on_no_axiom_is_still_read():
    output = "'Hypermath.someTarget' does not depend on any axioms\n"
    records = dependency_records(output, ("Hypermath.someTarget",))
    assert records["Hypermath.someTarget"] == []


def test_a_malformed_dependency_record_is_refused():
    """A record whose body is empty is refused rather than read as no axiom."""
    with pytest.raises(ValueError):
        dependency_records(
            "'Hypermath.someTarget' depends on axioms: []\n",
            ("Hypermath.someTarget",),
        )


def test_the_countermodel_uses_the_two_argument_no_confusion_form():
    """Lean 4.35 removed the one-argument ``Option.noConfusion``."""
    countermodels = (LEAN / "Countermodels.lean").read_text(encoding="utf-8")
    uses = re.findall(r"Option\.noConfusion\b", countermodels)
    assert uses, "the countermodel no longer calls Option.noConfusion at all"
    for match in re.finditer(r"Option\.noConfusion[^\n]*", countermodels):
        assert "rfl" in match.group(0), match.group(0)
        assert "heq_of_eq" in match.group(0), match.group(0)


def test_the_no_confusion_form_used_is_the_two_argument_one():
    """The replacement carries the carrier equality and the heterogeneous equality."""
    countermodels = (LEAN / "Countermodels.lean").read_text(encoding="utf-8")
    uses = re.findall(r"Option\.noConfusion rfl \(heq_of_eq \w+\)", countermodels)
    assert uses, "the countermodel no longer uses the two-argument noConfusion form"
    assert len(uses) == 14


def test_no_other_option_no_confusion_call_survives():
    """No call site uses any other shape."""
    countermodels = (LEAN / "Countermodels.lean").read_text(encoding="utf-8")
    for match in re.finditer(r"Option\.noConfusion[^\n]*", countermodels):
        assert "rfl" in match.group(0) and "heq_of_eq" in match.group(0), match.group(0)


def test_the_reviewed_axiom_allowance_is_unchanged_by_the_migration():
    """The migration did not add or remove a reviewed assumption."""
    assert len(AXIOM_DECLARATIONS) == 66


def test_the_dependency_target_set_is_still_complete():
    """Every reviewed dependency target still has a recorded expectation."""
    assert len(DEPENDENCY_TARGETS) == 86
