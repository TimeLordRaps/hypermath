"""Contract tests with bounded synthetic process observations, not Lean proofs."""

from __future__ import annotations

import copy
import json
import re
import sys
from pathlib import Path

import pytest

from hypermath_foundations import audit as audit_module
from hypermath_foundations import evaluate_gate, run_audit
from hypermath_foundations.__main__ import legacy_main, main
from hypermath_foundations._baseline import (
    AXIOM_DECLARATIONS,
    DEFINITION_DECLARATIONS,
    PROVED_DECLARATIONS,
    PROVED_DEPENDENCIES,
    TARGET_CLAIM,
    TARGET_STATEMENT,
    TRANSFINITE_CLAUSES,
)
from hypermath_foundations._inventory import SOURCE_PARAMETERS, lean_code
from hypermath_foundations._reports import (
    ACTION_COUNTERMODEL_DEPENDENCIES,
    TARGET_AT_LIMIT_DEPENDENCIES,
    COUNTERMODEL_DEPENDENCIES,
    COUNTERMODEL_TARGETS,
    DEPENDENCY_TARGETS,
    FULL_MODEL_DEPENDENCIES,
    GROUND_DERIVATION_DEPENDENCIES,
    GROUND_SYNTAX_DEPENDENCIES,
    LAYERED_DERIVATION_DEPENDENCIES,
    LAYER_AXIOM_HOME,
    LAYER_CONSUMPTION_SUPPORT,
    LAYER_DECLARATION_HOME,
    LAYER_BRIDGE_VOCABULARY,
    LAYER_HELD_ONLY_BY_ADMISSION,
    LAYER_SPENT_ONCE,
    LAYER_WHOLLY_CONSUMING,
    LAYER_UNCONSUMED,
    OBSERVATION_DEPENDENCIES,
    RECORD_ENCODING_DEPENDENCIES,
    RECORD_MACHINE_DEPENDENCIES,
    REPOSITORY,
    TARGET,
    TRACE_CHECK_TARGETS,
)


def dependency_output(*, admitted=False, kind="theorem", missing=None):
    lines = []
    declarations = {**AXIOM_DECLARATIONS, **DEFINITION_DECLARATIONS,
                    **{name: value + " := proofBody" for name, value in PROVED_DECLARATIONS.items()},
                    TARGET: TARGET_STATEMENT + " := proofBody"}
    for name, declaration in declarations.items():
        if name == TARGET:
            declaration = (TARGET_CLAIM if kind == "def" else
                           declaration.replace("theorem ", kind + " ", 1))
        lines.extend([f"HYPERMATH_DECL_BEGIN:{name}", declaration, f"HYPERMATH_DECL_END:{name}"])
    for name in DEPENDENCY_TARGETS:
        if name == missing:
            continue
        deps = (", ".join(sorted(PROVED_DEPENDENCIES[name]))
                if name in PROVED_DECLARATIONS else "Hypermath.axGroundSelf")
        if admitted and name == TARGET:
            deps = "sorryAx"
        lines.append(f"'{name}' depends on axioms: [{deps}]")
    return "\n".join(lines)


def countermodel_output():
    lines = []
    for name, dependencies in COUNTERMODEL_DEPENDENCIES.items():
        if dependencies:
            lines.append(f"'{name}' depends on axioms: [{", ".join(dependencies)}]")
        else:
            lines.append(f"'{name}' does not depend on any axioms")
    return "\n".join(lines)


def action_countermodel_output():
    lines = []
    for name, dependencies in ACTION_COUNTERMODEL_DEPENDENCIES.items():
        if dependencies:
            lines.append(f"'{name}' depends on axioms: [{', '.join(dependencies)}]")
        else:
            lines.append(f"'{name}' does not depend on any axioms")
    return "\n".join(lines)


def layer_consumption_output():
    """The smallest sweep with the shape the reviewed structure records.

    Five things are pinned, so the fixture has to reproduce those and nothing
    else. One declaration per consuming file carries every axiom of every layer
    that file consumes, which makes each support row exact and leaves precisely
    the reviewed five unconsumed. The singly-spent names are then lifted out of
    those bulk carriers and given to their one real consumer, which is the only
    way a count of exactly one can be reproduced without pinning every count.
    Two carriers per file rather than one, so that a layer with a single axiom
    and a single consuming file does not come out singly spent by accident, and
    so that a bulk axiom is never carried only by an admitted declaration. A
    wholly-consuming file has to have every one of its declarations carrying,
    since that is exactly what the fifth pinned fact says about it.

    A bridge file cannot take the bulk, because the sixth fact is the exact
    vocabulary each one reaches and the bulk is every name of every layer it
    touches. So the bridge carriers take their reviewed vocabulary instead ---
    which is also what makes the support rows for those files a consequence of
    the sixth table rather than an independent claim.

    The seventh fact needs nothing extra. A bridge file's vocabulary is drawn
    from the layers the theory files carry in bulk, so every name a bridge
    carrier takes is already taken inside the theory, and the seam-only set
    comes out empty exactly as the reviewed table says.
    """
    first: dict[str, list[str]] = {}
    for name, site in LAYER_DECLARATION_HOME.items():
        if len(first.setdefault(site, [])) < 2:
            first[site].append(name)
    carried = {}
    for site, sources in LAYER_CONSUMPTION_SUPPORT.items():
        bulk = sorted(
            axiom for axiom, home in LAYER_AXIOM_HOME.items()
            if home in sources and axiom not in LAYER_UNCONSUMED
            and axiom not in LAYER_SPENT_ONCE)
        carriers = ([name for name, home in LAYER_DECLARATION_HOME.items()
                     if home == site] if site in LAYER_WHOLLY_CONSUMING
                    else first[site])
        if site not in LAYER_WHOLLY_CONSUMING:
            bulk = sorted(LAYER_BRIDGE_VOCABULARY[site])
        for carrier in carriers:
            carried[carrier] = list(bulk)
    for axiom, consumer in LAYER_SPENT_ONCE.items():
        carried[consumer] = sorted(carried.get(consumer, []) + [axiom])
    for axiom in LAYER_HELD_ONLY_BY_ADMISSION:
        admitted = LAYER_SPENT_ONCE[axiom]
        carried[admitted] = sorted(set(carried[admitted]) | {"sorryAx"})
    lines = []
    for name in LAYER_DECLARATION_HOME:
        dependencies = carried.get(name)
        if dependencies:
            lines.append(f"'{name}' depends on axioms: [{', '.join(dependencies)}]")
        else:
            lines.append(f"'{name}' does not depend on any axioms")
    return "\n".join(lines)


@pytest.fixture
def checkout(tmp_path, monkeypatch):
    root = tmp_path / "checkout"
    project = Path(__file__).resolve().parents[1]
    files = {
        "L0_ground.hm": "ground", "L1_relations.hm": "relations",
        "L2_operations.hm": "operations", "L3_ordinatics.hm": "ordinal",
        "lean4/lean-toolchain": "leanprover/lean4:v4.35.0",
        "lean4/lakefile.toml": 'name = "Hypermath"', "lean4/Hypermath.lean": "import Hypermath",
        "lean4/Audit.lean": (project / "lean4/Audit.lean").read_text(encoding="utf-8"),
        "lean4/Countermodels.lean": (project / "lean4/Countermodels.lean").read_text(encoding="utf-8"),
        "lean4/TraceChecks.lean": (project / "lean4/TraceChecks.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/Trace.lean": (project / "lean4/Hypermath/Trace.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/Observation.lean": (project / "lean4/Hypermath/Observation.lean").read_text(encoding="utf-8"),
        "lean4/ObservationChecks.lean": (project / "lean4/ObservationChecks.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/GroundSyntax.lean": (
            project / "lean4/Hypermath/GroundSyntax.lean").read_text(encoding="utf-8"),
        "lean4/GroundSyntaxChecks.lean": (
            project / "lean4/GroundSyntaxChecks.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/GroundDerivation.lean": (
            project / "lean4/Hypermath/GroundDerivation.lean").read_text(encoding="utf-8"),
        "lean4/GroundDerivationChecks.lean": (
            project / "lean4/GroundDerivationChecks.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/GroundCode.lean": (
            project / "lean4/Hypermath/GroundCode.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/RecordEncoding.lean": (
            project / "lean4/Hypermath/RecordEncoding.lean").read_text(encoding="utf-8"),
        "lean4/RecordEncodingChecks.lean": (
            project / "lean4/RecordEncodingChecks.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/RecordMachine.lean": (
            project / "lean4/Hypermath/RecordMachine.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/RuleSubstitution.lean": (
            project / "lean4/Hypermath/RuleSubstitution.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/Sequential.lean": (
            project / "lean4/Hypermath/Sequential.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/UnaryFormation.lean": (
            project / "lean4/Hypermath/UnaryFormation.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/LayeredDerivation.lean": (
            project / "lean4/Hypermath/LayeredDerivation.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/ContextualComposition.lean": (
            project / "lean4/Hypermath/ContextualComposition.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/OperationalCorrespondence.lean": (
            project / "lean4/Hypermath/OperationalCorrespondence.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/PathLayers.lean": (
            project / "lean4/Hypermath/PathLayers.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/PathTransport.lean": (
            project / "lean4/Hypermath/PathTransport.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/TransportCountermodel.lean": (
            project / "lean4/Hypermath/TransportCountermodel.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/NondegenerateCycle.lean": (
            project / "lean4/Hypermath/NondegenerateCycle.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/RetainedExecution.lean": (
            project / "lean4/Hypermath/RetainedExecution.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/TerminalRetention.lean": (
            project / "lean4/Hypermath/TerminalRetention.lean").read_text(encoding="utf-8"),
        "lean4/LayeredDerivationChecks.lean": (
            project / "lean4/LayeredDerivationChecks.lean").read_text(encoding="utf-8"),
        "lean4/LayerConsumptionChecks.lean": (
            project / "lean4/LayerConsumptionChecks.lean").read_text(encoding="utf-8"),
        "lean4/SurfaceBridge.lean": (
            project / "lean4/SurfaceBridge.lean").read_text(encoding="utf-8"),
        "lean4/RecordMachineChecks.lean": (
            project / "lean4/RecordMachineChecks.lean").read_text(encoding="utf-8"),
        "lean4/FullAxiomModel.lean": (project / "lean4/FullAxiomModel.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/FiniteAction.lean": (
            project / "lean4/Hypermath/FiniteAction.lean").read_text(encoding="utf-8"),
        "lean4/FiniteActionCountermodel.lean": (
            project / "lean4/FiniteActionCountermodel.lean").read_text(encoding="utf-8"),
        "lean4/TargetAtLimitModel.lean": (
            project / "lean4/TargetAtLimitModel.lean").read_text(encoding="utf-8"),
        "lean4/Hypermath/L0Ground.lean": "-- fixture",
        "lean4/Hypermath/L1Relations.lean": "-- fixture",
        "lean4/Hypermath/L2Operations.lean": "-- fixture",
        "lean4/Hypermath/L3Ordinatics.lean": "namespace Hypermath\n" + "\n".join(
            f"axiom {name.removeprefix('Hypermath.')} : Prop" for name in AXIOM_DECLARATIONS),
    }
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.replace("\r\n", "\n").encode("utf-8"))
    subject = {"repository": REPOSITORY, "revision": "a" * 40, "dirty": False}
    monkeypatch.setattr(audit_module, "_subject", lambda _: copy.deepcopy(subject))
    monkeypatch.setattr(audit_module, "_find_lake", lambda _: "lake")

    def run(command, cwd, timeout, redact):
        assert 0 < timeout <= 300
        if command[-1] == "--version":
            return 0, "Lean (version 4.35.0, commit abc, Release)\n"
        if command[-1] == "Audit.lean":
            return 0, dependency_output()
        if command[-1] == "Countermodels.lean":
            return 0, countermodel_output()
        if command[-1] == "TraceChecks.lean":
            return 0, "\n".join(f"'{name}' does not depend on any axioms" for name in TRACE_CHECK_TARGETS)
        if command[-1] == "FiniteActionCountermodel.lean":
            return 0, action_countermodel_output()
        if command[-1] == "LayerConsumptionChecks.lean":
            return 0, layer_consumption_output()
        if command[-1] in {"GroundSyntaxChecks.lean", "GroundDerivationChecks.lean",
                           "RecordEncodingChecks.lean", "RecordMachineChecks.lean",
                           "LayeredDerivationChecks.lean"}:
            expected = {"GroundSyntaxChecks.lean": GROUND_SYNTAX_DEPENDENCIES,
                        "GroundDerivationChecks.lean": GROUND_DERIVATION_DEPENDENCIES,
                        "RecordEncodingChecks.lean": RECORD_ENCODING_DEPENDENCIES,
                        "RecordMachineChecks.lean": RECORD_MACHINE_DEPENDENCIES,
                        "LayeredDerivationChecks.lean": LAYERED_DERIVATION_DEPENDENCIES}[command[-1]]
            return 0, "\n".join(
                f"'{name}' depends on axioms: [{', '.join(dependencies)}]"
                if dependencies else f"'{name}' does not depend on any axioms"
                for name, dependencies in expected.items()
            )
        for filename, expected in (("ObservationChecks.lean", OBSERVATION_DEPENDENCIES),
                                   ("FullAxiomModel.lean", FULL_MODEL_DEPENDENCIES),
                                   ("TargetAtLimitModel.lean", TARGET_AT_LIMIT_DEPENDENCIES)):
            if command[-1] == filename:
                return 0, "\n".join(
                    f"'{name}' depends on axioms: [{', '.join(dependencies)}]"
                    if dependencies
                    else f"'{name}' does not depend on any axioms"
                    for name, dependencies in expected.items()
                )
        return 0, "Build completed successfully.\n"

    monkeypatch.setattr(audit_module, "_run_process", run)
    return root, subject, run


def test_fresh_success_preserves_relative_assumptions_and_unknown_bridges(checkout):
    root, _, _ = checkout
    report = run_audit(root)
    assert evaluate_gate(report)
    assert report["claims"]["self_derivation"]["status"] == "PASS"
    assert report["claims"]["source_adequacy"]["status"] == "UNKNOWN"
    assert not evaluate_gate(report, "recursive_arithmetic_completeness")
    assert len(report["declared_assumptions"]) == 66
    assert str(root) not in json.dumps(report)


@pytest.mark.parametrize("alter", [
    lambda out: out.replace(f"'{TARGET}' depends on axioms: [Hypermath.axGroundSelf]", ""),
    lambda out: out.replace(f"theorem {TARGET}", f"axiom {TARGET}"),
    lambda out: out + f"\n'{TARGET}' depends on axioms: [Hypermath.axGroundSelf]",
    lambda out: "",
])
def test_missing_or_malformed_target_is_not_pass(checkout, monkeypatch, alter):
    root, _, run = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, alter(dependency_output())) if cmd[-1] == "Audit.lean"
                        else run(cmd, *args))
    report = run_audit(root)
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert report["checks"]["dependency_output"]["status"] == "FAIL"
    assert not evaluate_gate(report)


def test_admitted_target_keeps_build_success_separate(checkout, monkeypatch):
    root, _, run = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, dependency_output(admitted=True)) if cmd[-1] == "Audit.lean"
                        else run(cmd, *args))
    report = run_audit(root)
    assert report["execution"]["completed"] is True
    assert report["checks"]["lean_build"]["status"] == "PASS"
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert report["checks"]["proof_admissibility"]["status"] == "FAIL"
    assert not evaluate_gate(report)
    report["claims"]["self_derivation"]["status"] = "PASS"
    report["target"]["dependencies"] = []
    assert not evaluate_gate(report)


def test_named_target_is_not_a_closed_proof(checkout, monkeypatch):
    root, _, run = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, dependency_output(kind="def")) if cmd[-1] == "Audit.lean"
                        else run(cmd, *args))
    report = run_audit(root)
    assert report["execution"]["completed"] is True
    assert report["checks"]["assumption_policy"]["status"] == "PASS"
    assert report["checks"]["proof_admissibility"]["attempted"] is True
    assert report["checks"]["proof_admissibility"]["status"] == "FAIL"
    assert report["target"]["kind"] == "def"
    assert report["target"]["statement"] == TARGET_CLAIM
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert not evaluate_gate(report)
    # Forging the summary cannot turn the actual definition report into proof.
    report["target"].update(kind="theorem", statement=TARGET_STATEMENT)
    report["checks"]["proof_admissibility"]["status"] = "PASS"
    report["claims"]["self_derivation"]["status"] = "PASS"
    assert not evaluate_gate(report)


@pytest.mark.parametrize("replacement", [
    f"def {TARGET} : Prop := True",
    f"def {TARGET} : Prop := Hypermath.driverCycleClaim → Hypermath.driverCycleClaim",
    f"theorem {TARGET} : Hypermath.driverCycleClaim → Hypermath.selfDerivation := proofBody",
])
def test_named_target_body_and_closed_shape_are_bound(checkout, monkeypatch, replacement):
    root, _, run = checkout
    output = dependency_output(kind="def").replace(TARGET_CLAIM, replacement)
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, output) if cmd[-1] == "Audit.lean" else run(cmd, *args))
    report = run_audit(root)
    assert report["checks"]["assumption_policy"]["status"] == "FAIL"
    assert report["checks"]["proof_admissibility"]["status"] == "FAIL"
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert not evaluate_gate(report)


@pytest.mark.parametrize("mutation", [
    lambda r: r["inputs"]["after"].update({"L0_ground.hm": "0" * 64}),
    lambda r: r["inputs"].update(sha256="0" * 64),
    lambda r: r["subject_after"].update(revision="b" * 40),
    lambda r: r["checks"]["lean_build"].update(exit_code=1),
    lambda r: r["checks"]["countermodel"].update(output=""),
    lambda r: r["checks"]["finite_trace"].update(output=""),
    lambda r: r["execution"].update(mode="inventory"),
    lambda r: r.update(declared_assumptions=[]),
    lambda r: r["claims"]["source_adequacy"].update(status="PASS"),
    lambda r: r["toolchain"].update(observed="Lean (version 4.15.0, Release)"),
])
def test_inconsistent_pass_reports_are_rejected(checkout, mutation):
    report = run_audit(checkout[0])
    mutation(report)
    assert not evaluate_gate(report)


@pytest.mark.parametrize("value", [None, {}, {"format": "hypermath-audit-1"}, [], "PASS"])
def test_malformed_gate_fails_closed(value):
    assert not evaluate_gate(value)


def test_dirty_bytes_are_auditable_but_default_consumption_requires_clean(checkout):
    root, subject, _ = checkout
    subject["dirty"] = True
    report = run_audit(root)
    assert report["claims"]["self_derivation"]["status"] == "PASS"
    assert not evaluate_gate(report)
    assert evaluate_gate(report, require_clean=False)


def test_mutation_during_process_invalidates_evidence(checkout, monkeypatch):
    root, _, run = checkout

    def changing_run(cmd, *args):
        if cmd[-1] == "Countermodels.lean":
            (root / "L0_ground.hm").write_text("changed", encoding="utf-8")
        return run(cmd, *args)

    monkeypatch.setattr(audit_module, "_run_process", changing_run)
    report = run_audit(root)
    assert not report["inputs"]["stable"]
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert not evaluate_gate(report)


def test_inventory_never_passes_proof_gate(checkout, monkeypatch):
    root, _, _ = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda *a: pytest.fail("Lean ran"))
    report = run_audit(root, inventory_only=True)
    assert report["execution"]["completed"]
    assert all(c["status"] == "UNKNOWN" and not c["attempted"]
               for c in report["checks"].values())
    assert not evaluate_gate(report)


def test_missing_tool_is_unknown(checkout, monkeypatch):
    def missing(_):
        raise FileNotFoundError("lake unavailable")

    monkeypatch.setattr(audit_module, "_find_lake", missing)
    report = run_audit(checkout[0])
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


def test_timeout_invalidates_run(checkout, monkeypatch):
    root, _, run = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (124, "partial output") if cmd[-1] == "build" else run(cmd, *args))
    report = run_audit(root, timeout=0.1)
    assert report["checks"]["lean_build"]["exit_code"] == 124
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    assert not evaluate_gate(report)


def test_real_subprocess_timeout_is_bounded(tmp_path):
    code, _ = audit_module._run_process(
        [sys.executable, "-u", "-c", "import time; print('entered', flush=True); time.sleep(5)"],
        tmp_path, 0.2, lambda text: text,
    )
    assert code == 124


def test_nested_comments_and_strings_are_not_admissions():
    code = lean_code('/- sorry /- admit -/ -/\n-- sorryAx\ndef s := "sorry"\ntheorem x := by sorry')
    assert code.count("sorry") == 1


def test_redaction_preserves_relative_evidence(tmp_path):
    redact = audit_module._redactor(tmp_path)
    assert str(tmp_path) not in redact(f"{tmp_path}/lean4/Audit.lean")
    assert "Z:" not in redact("error at Z" + ":\\private\\source.lean:12")
    assert redact("Hypermath/L0Ground.lean:12") == "Hypermath/L0Ground.lean:12"


@pytest.mark.parametrize("flags", [[], ["--require-self-derivation"]])
def test_cli_rejects_completed_execution_with_changed_policy_source(checkout, flags):
    root = checkout[0]
    with (root / "lean4/Hypermath/GroundSyntax.lean").open("a", encoding="utf-8") as file:
        file.write("\n-- Byte policy no longer matches the reviewed source.\n")
    assert main(["audit", "--root", str(root), "--output", "report.json", *flags]) == 1
    report = json.loads((root / "report.json").read_text())
    assert report["execution"]["completed"] is True
    assert report["checks"]["assumption_policy"]["status"] == "FAIL"


def test_cli_software_completion_and_strict_gates(checkout, capsys):
    root = str(checkout[0])
    argv = ["audit", "--root", root, "--output", "report.json"]
    assert main([*argv, "--inventory-only"]) == 0
    assert main([*argv, "--require-complete"]) == 2
    assert main([*argv, "--require-self-derivation"]) == 0
    assert main(["audit", "--root", root, "--output", "../escape.json"]) == 1
    capsys.readouterr()


@pytest.mark.parametrize("code", [1, 124])
def test_legacy_tool_failure_precedes_remaining_admissions(checkout, monkeypatch, code):
    root, _, run = checkout
    path = root / "lean4/Hypermath/L3Ordinatics.lean"
    with path.open("a", encoding="utf-8") as file:
        file.write("\ntheorem admitted : True := by sorry\n")
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (code, "failed") if cmd[-1] == "build" else run(cmd, *args))
    assert legacy_main(root, ["--output", "legacy.json"]) == code


@pytest.mark.parametrize("alter", [
    lambda out: out.replace(TARGET_STATEMENT, f"theorem {TARGET} : True"),
    lambda out: out.replace(AXIOM_DECLARATIONS["Hypermath.axGroundSelf"],
                           "axiom Hypermath.axGroundSelf : False"),
    lambda out: out.replace(DEFINITION_DECLARATIONS["Hypermath.D"],
                           "def Hypermath.D : Hypermath.Form → Hypermath.Form → Prop := fun _ _ => True"),
    lambda out: out.replace(PROVED_DECLARATIONS["Hypermath.dEntryEndpointIteration"],
                           "theorem Hypermath.dEntryEndpointIteration : True"),
    lambda out: out.replace(DEFINITION_DECLARATIONS["Hypermath.finiteApplyFromGround"],
                           "def Hypermath.finiteApplyFromGround : Hypermath.Form → Prop := fun _ => True"),
    lambda out: out.replace(PROVED_DECLARATIONS["Hypermath.notGroundSpanningClaim"],
                           "theorem Hypermath.notGroundSpanningClaim : Hypermath.groundSpanningClaim"),
    lambda out: out.replace(DEFINITION_DECLARATIONS["Hypermath.DriverCycleWitness"],
                           DEFINITION_DECLARATIONS["Hypermath.DriverCycleWitness"].replace(
                               "Eq (Hypermath.Trace.length path) 2", "Eq (Hypermath.Trace.length path) 0")),
    lambda out: out.replace(DEFINITION_DECLARATIONS["Hypermath.SimulationStep"],
                           DEFINITION_DECLARATIONS["Hypermath.SimulationStep"].replace(
                               "Hypermath.Simulation y x", "Hypermath.Congruent y x")),
    lambda out: out.replace(DEFINITION_DECLARATIONS["Hypermath.FiniteSuccessorAgreement"],
                           "def Hypermath.FiniteSuccessorAgreement : Prop := True"),
    lambda out: out.replace("'Hypermath.dIsReflexive' depends on axioms: [Hypermath.Congruent, Hypermath.Form, Hypermath.f2f]",
                           "'Hypermath.dIsReflexive' depends on axioms: [sorryAx, Hypermath.Form]"),
    lambda out: out.replace("'Hypermath.dIsReflexive' depends on axioms: [Hypermath.Congruent, Hypermath.Form, Hypermath.f2f]",
                           "'Hypermath.dIsReflexive' depends on axioms: [Hypermath.axGroundSelf]"),
    lambda out: out.replace("depends on axioms: [Hypermath.axGroundSelf]",
                           "depends on axioms: [Foreign.hiddenOracle]"),
])
def test_changed_statement_or_unreviewed_assumption_is_unknown(checkout, monkeypatch, alter):
    root, _, run = checkout
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, alter(dependency_output())) if cmd[-1] == "Audit.lean"
                        else run(cmd, *args))
    report = run_audit(root)
    assert report["execution"]["completed"]
    assert report["checks"]["assumption_policy"]["status"] == "FAIL"
    assert report["claims"]["self_derivation"]["status"] == "UNKNOWN"
    report["claims"]["self_derivation"]["status"] = "PASS"
    report["checks"]["assumption_policy"]["status"] = "PASS"
    report["checks"]["proof_admissibility"]["status"] = "PASS"
    assert not evaluate_gate(report)


@pytest.mark.parametrize("name,deps", [
    ("Hypermath.finiteApplyGround", "Hypermath.Form, Hypermath.f2f, Hypermath.ground, Hypermath.axLimitNotFinite"),
    ("Hypermath.notGroundSpanningClaim", "Hypermath.Form"),
])
def test_milestone_dependencies_cannot_gain_or_hide_assumptions(checkout, monkeypatch, name, deps):
    root, _, run = checkout
    expected = ", ".join(sorted(PROVED_DEPENDENCIES[name]))
    output = dependency_output().replace(f"'{name}' depends on axioms: [{expected}]",
                                         f"'{name}' depends on axioms: [{deps}]")
    monkeypatch.setattr(audit_module, "_run_process", lambda cmd, *args:
                        (0, output) if cmd[-1] == "Audit.lean" else run(cmd, *args))
    report = run_audit(root)
    assert report["checks"]["assumption_policy"]["status"] == "FAIL"
    assert not evaluate_gate(report)


@pytest.mark.parametrize("process,filename", [("finite_trace", "TraceChecks.lean"),
                                             ("observation", "ObservationChecks.lean")])
@pytest.mark.parametrize("dependency", ["sorryAx", "Foreign.oracle", "propext"])
def test_constructive_trace_probes_require_no_axioms(checkout, monkeypatch, dependency, process, filename):
    root, _, run = checkout

    def altered(cmd, *args):
        code, output = run(cmd, *args)
        if cmd[-1] == filename:
            output = output.replace("does not depend on any axioms",
                                    f"depends on axioms: [{dependency}]", 1)
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"][process]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


@pytest.mark.parametrize("name,replacement", [
    ("Hypermath.Observation.chosenDecoder_correct", "does not depend on any axioms"),
    ("Hypermath.Observation.compatible_iff_decoder", "depends on axioms: [propext]"),
    ("Hypermath.Observation.reuse_preserves_observations", "depends on axioms: [Classical.choice]"),
    ("Hypermath.Observation.equality_queries_iff_injective", "depends on axioms: [sorryAx]"),
])
def test_reification_dependency_policy_is_exact(checkout, monkeypatch, name, replacement):
    root, _, run = checkout

    def altered(cmd, *args):
        code, output = run(cmd, *args)
        if cmd[-1] == "ObservationChecks.lean":
            output = "\n".join(
                f"'{name}' {replacement}" if line.startswith(f"'{name}' ") else line
                for line in output.splitlines()
            )
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["observation"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


@pytest.mark.parametrize("path", ["lean4/Audit.lean", "lean4/Hypermath/Trace.lean", "lean4/TraceChecks.lean",
                                  "lean4/Hypermath/Observation.lean", "lean4/ObservationChecks.lean",
                                  "lean4/FullAxiomModel.lean", "lean4/Hypermath/FiniteAction.lean",
                                  "lean4/FiniteActionCountermodel.lean",
                                  "lean4/TargetAtLimitModel.lean",
                                  "lean4/Hypermath/GroundSyntax.lean", "lean4/GroundSyntaxChecks.lean",
                                  "lean4/Hypermath/GroundDerivation.lean",
                                  "lean4/GroundDerivationChecks.lean",
                                  "lean4/Hypermath/GroundCode.lean",
                                  "lean4/Hypermath/RecordEncoding.lean",
                                  "lean4/RecordEncodingChecks.lean",
                                  "lean4/Hypermath/RecordMachine.lean",
                                  "lean4/Hypermath/RuleSubstitution.lean",
                                  "lean4/Hypermath/Sequential.lean",
                                  "lean4/Hypermath/UnaryFormation.lean",
                                  "lean4/Hypermath/LayeredDerivation.lean",
                                  "lean4/Hypermath/ContextualComposition.lean",
                                  "lean4/Hypermath/OperationalCorrespondence.lean",
                                  "lean4/Hypermath/TerminalRetention.lean",
                                  "lean4/Hypermath/RetainedExecution.lean",
                                  "lean4/Hypermath/PathLayers.lean",
                                  "lean4/Hypermath/PathTransport.lean",
                                  "lean4/Hypermath/TransportCountermodel.lean",
                                  "lean4/LayeredDerivationChecks.lean",
                                  "lean4/LayerConsumptionChecks.lean",
                                  "lean4/SurfaceBridge.lean",
                                  "lean4/RecordMachineChecks.lean"])
def test_replaced_reporter_or_trace_cannot_authorize_its_own_output(checkout, path):
    root, _, _ = checkout
    (root / path).write_text('#eval IO.println "forged report"', encoding="utf-8")
    report = run_audit(root)
    assert report["checks"]["assumption_policy"]["status"] == "FAIL"
    assert not evaluate_gate(report)


@pytest.mark.parametrize("alteration", ["missing", "hidden_source_rule", "admission", "failure"])
@pytest.mark.parametrize("fragment,reporter,namespace", [
    ("ground_syntax", "GroundSyntaxChecks.lean", "GroundSyntax"),
    ("ground_derivation", "GroundDerivationChecks.lean", "GroundDerivation"),
])
def test_ground_fragment_requires_exact_proof_dependencies(
    checkout, monkeypatch, alteration, fragment, reporter, namespace,
):
    root, _, run = checkout

    def altered(command, *args):
        code, output = run(command, *args)
        if command[-1] == reporter:
            if alteration == "missing":
                output = "\n".join(line for line in output.splitlines()
                                   if f"{namespace}.native_check_sound'" not in line)
            elif alteration == "hidden_source_rule":
                output = output.replace("Hypermath.axDiff, ", "")
            elif alteration == "admission":
                output = output.replace("does not depend on any axioms",
                                        "depends on axioms: [sorryAx]", 1)
            else:
                code = 1
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"][fragment]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


@pytest.mark.parametrize("alteration", ["missing", "hidden_choice", "admission", "failure"])
def test_record_encoding_requires_exact_proof_dependencies(checkout, monkeypatch, alteration):
    root, _, run = checkout

    def altered(command, *args):
        code, output = run(command, *args)
        if command[-1] == "RecordEncodingChecks.lean":
            if alteration == "missing":
                output = "\n".join(line for line in output.splitlines()
                                   if "RecordEncoding.checkNumbers_sound'" not in line)
            elif alteration == "hidden_choice":
                output = output.replace("Classical.choice, ", "")
            elif alteration == "admission":
                output = output.replace("does not depend on any axioms",
                                        "depends on axioms: [sorryAx]", 1)
            else:
                code = 1
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["record_encoding"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


@pytest.mark.parametrize("alteration", [
    "missing_execution", "missing_replay", "missing_schema", "missing_call_binding",
    "extra_choice", "hidden_propext", "admission", "failure",
])
def test_record_machine_requires_exact_execution_dependencies(checkout, monkeypatch, alteration):
    root, _, run = checkout

    def altered(command, *args):
        code, output = run(command, *args)
        if command[-1] == "RecordMachineChecks.lean":
            if alteration.startswith("missing_"):
                target = {
                    "missing_execution": "RecordMachine.execute_program",
                    "missing_replay": "RecordMachine.checkTrace_iff",
                    "missing_schema": "RuleSubstitution.encodedExecute_program",
                    "missing_call_binding": "RuleSubstitution.runCallTerm_toTerm",
                }[alteration]
                output = "\n".join(line for line in output.splitlines()
                                   if f"Hypermath.{target}'" not in line)
            elif alteration == "extra_choice":
                output = output.replace("[propext]", "[Classical.choice, propext]", 1)
            elif alteration == "hidden_propext":
                output = output.replace("depends on axioms: [propext]",
                                        "does not depend on any axioms", 1)
            elif alteration == "admission":
                output = output.replace("does not depend on any axioms",
                                        "depends on axioms: [sorryAx]", 1)
            else:
                code = 1
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["record_machine"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


def test_default_library_build_covers_reporter_imports():
    """A cached local module must not conceal a missing clean-build dependency."""
    root = Path(__file__).resolve().parents[1] / "lean4"

    def local_imports(path):
        source = lean_code(path.read_text(encoding="utf-8"))
        return {name for name in re.findall(r"(?m)^import\s+(Hypermath(?:\.[\w]+)*)", source)}

    def closure(pending):
        visited = set()
        while pending:
            name = pending.pop()
            if name not in visited:
                visited.add(name)
                pending.update(local_imports(root / (name.replace(".", "/") + ".lean")))
        return visited

    built = closure({"Hypermath"})
    for reporter in root.glob("*.lean"):
        required = closure(local_imports(reporter))
        assert required <= built, f"{reporter.name} imports modules absent from the default build"


@pytest.mark.parametrize("alteration", [
    "missing", "missing_closure_boundary", "missing_operation_binding", "missing_sequencing_execution",
    "missing_sequencing_algebra", "missing_arithmetic_map",
    "missing_fixed_term_boundary", "missing_pair_recovery", "missing_model_term_boundary",
    "missing_primitive_checker_boundary", "missing_terminal_merge", "missing_valid_witnesses",
    "hidden_choice", "extra_choice", "admission",
])
def test_faithful_model_requires_exact_dependencies(checkout, monkeypatch, alteration):
    root, _, run = checkout

    def altered(command, *args):
        code, output = run(command, *args)
        if command[-1] == "FullAxiomModel.lean":
            if alteration == "missing":
                output = "\n".join(line for line in output.splitlines()
                                   if "FullAxiomModel.interpreted_record_recovered'" not in line)
            elif alteration == "missing_closure_boundary":
                output = "\n".join(line for line in output.splitlines()
                                   if "FullAxiomModel.native_closure_is_not_record_acceptance'"
                                   not in line)
            elif alteration == "missing_operation_binding":
                output = "\n".join(line for line in output.splitlines()
                                   if "FullAxiomModel.full_clauses_without_coherent_source_sequence'"
                                   not in line)
            elif alteration == "missing_sequencing_execution":
                output = "\n".join(line for line in output.splitlines()
                                   if "Sequential.program_composition_executes'" not in line)
            elif alteration == "missing_sequencing_algebra":
                output = "\n".join(line for line in output.splitlines()
                                   if "Sequential.programSequencing'" not in line)
            elif alteration == "missing_arithmetic_map":
                output = "\n".join(line for line in output.splitlines()
                                   if "Sequential.programLength'" not in line)
            elif alteration == "missing_fixed_term_boundary":
                output = "\n".join(line for line in output.splitlines()
                                   if "UnaryFormation.no_term_identity'" not in line)
            elif alteration == "missing_pair_recovery":
                output = "\n".join(line for line in output.splitlines()
                                   if "UnaryFormation.no_term_pair_encoder'" not in line)
            elif alteration == "missing_model_term_boundary":
                output = "\n".join(line for line in output.splitlines()
                                   if "FullAxiomModel.full_clauses_without_fixed_term_composition'"
                                   not in line)
            elif alteration in {"missing_primitive_checker_boundary", "missing_terminal_merge", "missing_valid_witnesses"}:
                target = {"missing_primitive_checker_boundary": "FullAxiomModel.full_clauses_without_primitive_frame_checker'",
                          "missing_terminal_merge": "TerminalRetention.merged_fixed_states'",
                          "missing_valid_witnesses": "FullAxiomModel.terminal_witnesses_accepted'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration == "hidden_choice":
                output = output.replace("Classical.choice, ", "")
            elif alteration == "extra_choice":
                output = output.replace("[propext]", "[Classical.choice, propext]", 1)
            else:
                output = output.replace("[propext]", "[propext, sorryAx]", 1)
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["full_model"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


@pytest.mark.parametrize("alteration", [
    "missing_composition", "missing_recovery", "hidden_dependency", "admission", "process_failure",
    "missing_context", "missing_history", "missing_premise_rejection",
    "missing_operational_check", "missing_layer_commutation", "missing_alias_counterexample",
    "missing_retained_composition", "missing_history_retention", "missing_retained_soundness",
    "missing_native_composition", "missing_cycle_recovery", "missing_reachability_boundary", "hidden_native_dependency",
    "missing_transport_law", "missing_transport_composition", "missing_transport_counterexample", "hidden_transport_dependency",
    "missing_full_transport_model", "missing_transport_cycle", "missing_finite_reproduction_obstruction",
])
def test_layered_preservation_requires_exact_evidence(checkout, monkeypatch, alteration):
    root, _, run = checkout

    def altered(command, *args):
        code, output = run(command, *args)
        if command[-1] == "LayeredDerivationChecks.lean":
            if alteration == "missing_composition":
                output = "\n".join(line for line in output.splitlines()
                                   if "LayeredDerivation.composition_lift_preserves'" not in line)
            elif alteration == "missing_recovery":
                output = "\n".join(line for line in output.splitlines()
                                   if "LayeredDerivation.recoverThrough_iterateLift'" not in line)
            elif alteration in {"missing_context", "missing_history", "missing_premise_rejection"}:
                target = {"missing_context": "ContextualComposition.checked_context'",
                          "missing_history": "ContextualComposition.lifted_history'",
                          "missing_premise_rejection": "LayeredDerivationChecks.unsupported_premise_rejected'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration in {"missing_operational_check", "missing_layer_commutation", "missing_alias_counterexample"}:
                target = {"missing_operational_check": "OperationalCorrespondence.represented_composition_check'",
                          "missing_layer_commutation": "OperationalCorrespondence.run_lift_commutes'",
                          "missing_alias_counterexample": "LayeredDerivationChecks.canonical_check_does_not_iterate'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration in {"missing_retained_composition", "missing_history_retention", "missing_retained_soundness"}:
                target = {"missing_retained_composition": "RetainedExecution.composition_lift_preserves'",
                          "missing_history_retention": "RetainedExecution.Checks.erased_history_retained'",
                          "missing_retained_soundness": "RetainedExecution.checked_surface_sound'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration in {"missing_native_composition", "missing_cycle_recovery", "missing_reachability_boundary"}:
                target = {"missing_native_composition": "PathLayers.native_composition_lift_preserves'",
                          "missing_cycle_recovery": "PathLayers.recoverCycle_reifyCycle'",
                          "missing_reachability_boundary": "PathLayers.nonempty_iff_base'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration in {"missing_transport_law", "missing_transport_composition", "missing_transport_counterexample"}:
                target = {"missing_transport_law": "PathTransport.native_law_iff_transfer'",
                          "missing_transport_composition": "PathTransport.reproduce_compose'",
                          "missing_transport_counterexample": "PathTransport.Checks.related_without_connector'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration in {"missing_full_transport_model", "missing_transport_cycle", "missing_finite_reproduction_obstruction"}:
                target = {"missing_full_transport_model": "HypermathTransportCountermodel.full_axioms_hold'",
                          "missing_transport_cycle": "HypermathTransportCountermodel.cycleWitness'",
                          "missing_finite_reproduction_obstruction": "HypermathTransportCountermodel.no_finite_reproduction'"}[alteration]
                output = "\n".join(line for line in output.splitlines() if target not in line)
            elif alteration == "hidden_transport_dependency":
                marker = "'Hypermath.PathTransport.native_law_iff_transfer'"
                before, after = output.split(marker, 1)
                output = before + marker + after.replace(" Hypermath.Simulation,", "", 1)
            elif alteration == "hidden_native_dependency":
                output = output.replace(", Hypermath.filtrationSimCong", "")
            elif alteration == "hidden_dependency":
                output = output.replace("Quot.sound, ", "")
            elif alteration == "admission":
                output = output.replace("[propext]", "[propext, sorryAx]", 1)
            else:
                code = 1
        return code, output

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["layered_derivation"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)


def test_timeout_validation(checkout):
    for timeout in (0, -1, 301, True, float("nan")):
        with pytest.raises(ValueError):
            run_audit(checkout[0], timeout=timeout)


@pytest.mark.parametrize("relative_path", [
    "lean4/FullAxiomModel.lean",
    "lean4/FiniteActionCountermodel.lean",
    "lean4/TargetAtLimitModel.lean",
])
def test_full_models_cover_exact_reviewed_logical_clause_types(relative_path):
    """The model must cover the actual axiom list, not a smaller lookalike."""
    import re

    path = Path(__file__).resolve().parents[1] / relative_path
    source = lean_code(path.read_text(encoding="utf-8"))
    fields = source.split("structure FullAxioms : Prop where\n", 1)[1].split("\ntheorem ", 1)[0]
    actual = dict(re.findall(r"^  (\w+) : (.+)$", fields, re.M))
    # Hypermath.ordinatics is one assumption carrying five clauses. A model covers
    # it by satisfying each clause, so the reviewed clause list expands it into the
    # four transfinite laws and the declared deriver position, which are proved here
    # and assumed in the ordinatics package.
    clauses = {**AXIOM_DECLARATIONS,
               **{name: PROVED_DECLARATIONS[name] for name in TRANSFINITE_CLAUSES}}
    expected = {
        name.removeprefix("Hypermath."): declaration.split(" : ", 1)[1].replace("Hypermath.", "")
        for name, declaration in clauses.items()
        if name.removeprefix("Hypermath.") not in SOURCE_PARAMETERS
        and name != "Hypermath.ordinatics"
    }
    assert len(actual) == len(expected) == 44
    # The model restates each clause in the model's own notation, and the
    # reviewed baseline records what the kernel *prints* for it. The two are
    # the same proposition written two ways: the kernel prints a
    # non-dependent arrow as `∀ (x y : Form), ...`, while the model writes
    # `Form → Form → ...`. Comparing the two texts directly would report a
    # difference in notation as a difference in the clause, so both are put
    # into one canonical form: a chain of arrows over bare types becomes a
    # `∀` over the matching binder list.
    def normalise(text: str) -> str:
        text = re.sub(r"\s+", " ", text).strip()
        # `T → T → rest` is `∀ (x y : T), rest`.
        match = re.match(r"^((?:[A-Za-z_][A-Za-z0-9_.]* → )+)(.*)$", text)
        if match:
            types = [part.strip() for part in match.group(1).split("→") if part.strip()]
            return f"∀ ({', '.join(types)}), {match.group(2)}"
        # `∀ (x y : T), rest` keeps only the bound types: the binder names do
        # not affect the proposition, and the two notations name the binders
        # differently. A binder group `x y : T` binds two names of one type,
        # so it contributes that type twice.
        match = re.match(r"^∀ \(([^()]*)\), (.*)$", text)
        if match:
            types: list[str] = []
            for part in match.group(1).split(","):
                part = part.strip()
                if not part:
                    continue
                names, _, typ = part.rpartition(" : ")
                types.extend([typ.strip()] * len(names.split()))
            return f"∀ ({', '.join(types)}), {match.group(2)}"
        return text

    assert {name: normalise(text) for name, text in actual.items()} == {
        name: normalise(text) for name, text in expected.items()
    }


def test_transport_model_is_refuted_by_the_closing_incongruence_clause():
    """The transport countermodel models the 39 pre-closure clauses, not the 44.

    Its `=~` is total, and `axDiffCongruent` denies `f2f x =~ ground`. The model
    is kept as evidence about the earlier clause set, so its structure must list
    exactly the reviewed clauses less the five closing ones, and the refutation
    must stand in Lean and in the sweep that reports on it.
    """
    root = Path(__file__).resolve().parents[1]
    source = lean_code((root / "lean4/Hypermath/TransportCountermodel.lean")
                       .read_text(encoding="utf-8"))
    fields = source.split("structure FullAxioms : Prop where\n", 1)[1].split("\ntheorem ", 1)[0]
    listed = set(re.findall(r"^  (\w+) : ", fields, re.M))
    closing = {"axDiffCongruent", "axSimilarRefl", "axSimilarSymm",
               "axCongruentTrans", "axCongruentPathSymm"}
    reviewed = {name.removeprefix("Hypermath.") for name in AXIOM_DECLARATIONS
                if name.removeprefix("Hypermath.") not in SOURCE_PARAMETERS
                and name != "Hypermath.ordinatics"}
    reviewed |= {name.removeprefix("Hypermath.").split(".")[-1] for name in TRANSFINITE_CLAUSES}
    assert closing <= reviewed
    assert listed == reviewed - closing, sorted(listed ^ (reviewed - closing))
    assert len(listed) == 39

    statement = re.search(
        r"theorem transport_violates_axDiffCongruent :\s*(.*?):=", source, re.S)
    assert statement is not None, "the refutation is gone"
    assert " ".join(statement.group(1).split()) == "¬ ∀ x : Form, ¬ Congruent (f2f x) ground"
    sweep = (root / "lean4/LayerConsumptionChecks.lean").read_text(encoding="utf-8")
    assert ("#print axioms HypermathTransportCountermodel.transport_violates_axDiffCongruent"
            in sweep.splitlines())
    assert ("HypermathTransportCountermodel.transport_violates_axDiffCongruent"
            in LAYER_DECLARATION_HOME)


def test_transport_model_uses_native_cycle_and_reproduction_contracts():
    """A countermodel must interpret the actual targets, including the stronger witness."""
    import re

    root = Path(__file__).resolve().parents[1]

    def body(relative, marker):
        source = lean_code((root / relative).read_text(encoding="utf-8"))
        tail = source.split(marker, 1)[1]
        content = re.split(r"(?m)^(?:noncomputable )?(?:def|abbrev|theorem|structure) ", tail, 1)[0]
        return " ".join(content.replace("Hypermath.Trace", "Trace").split())

    model = "lean4/Hypermath/TransportCountermodel.lean"
    assert body(model, "structure DriverCycleWitness where") == body(
        "lean4/Hypermath/L3Ordinatics.lean", "structure DriverCycleWitness where")
    assert body(model, "def NativeOneStepLaw : Prop :=") == body(
        "lean4/Hypermath/PathTransport.lean", "def NativeOneStepLaw : Prop :=")
    native_target = body("lean4/Hypermath/L3Ordinatics.lean", "def selfDerivation : Prop :=")
    # This infix notation is Simulation in the native namespace.
    native_target = native_target.replace(
        "f2f (f2f deriver) ≡ deriver", "Simulation (f2f (f2f deriver)) deriver")
    assert body(model, "def selfDerivation : Prop :=") == native_target


@pytest.mark.parametrize("alter", [
    lambda out: out.replace(
        "depends on axioms: [Quot.sound, propext]",
        "depends on axioms: [propext]",
        1,
    ),
    lambda out: out.replace(
        "does not depend on any axioms",
        "depends on axioms: [Classical.choice]",
        1,
    ),
    lambda out: out.replace(
        "depends on axioms: [Quot.sound, propext]",
        "depends on axioms: [Quot.sound,, propext]",
        1,
    ),
    lambda out: out + "\n'HypermathFiniteActionCountermodel.full_axioms_hold' "
    "depends on axioms: [sorryAx",
    lambda out: out.replace("'HypermathFiniteActionCountermodel.no_nonzero_D_entry' "
                           "depends on axioms: [propext]", ""),
])
def test_finite_action_model_requires_exact_dependency_surface(checkout, monkeypatch, alter):
    root, _, run = checkout

    def altered(command, *args):
        if command[-1] == "FiniteActionCountermodel.lean":
            return 0, alter(action_countermodel_output())
        return run(command, *args)

    monkeypatch.setattr(audit_module, "_run_process", altered)
    report = run_audit(root)
    assert report["checks"]["finite_action"]["status"] == "FAIL"
    assert not report["execution"]["completed"]
    assert not evaluate_gate(report)
