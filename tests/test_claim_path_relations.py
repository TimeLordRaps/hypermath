# Copyright 2026 Tyler Roost / TimeLordRaps
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.

"""Regression tests for claim-set congruence and abstraction semantics."""

from hypermath_foundations import (
    DerivationClaimPath,
    FormTerm,
    SatisfiableAbstractionEdge,
)


def test_congruence_uses_grounded_claim_set_not_route() -> None:
    ground = FormTerm.ground()
    a = FormTerm("a")
    b = FormTerm("b")
    first = DerivationClaimPath((ground, a, b, ground))
    reordered = DerivationClaimPath((ground, b, a))
    repeated = DerivationClaimPath((ground, a, a, b))

    assert first.congruent_to(reordered)
    assert reordered.congruent_to(first)
    assert first.congruent_to(repeated)


def test_congruence_requires_ground_even_when_claim_sets_match() -> None:
    a = FormTerm("a")
    b = FormTerm("b")
    first = DerivationClaimPath((a, b, a))
    reordered = DerivationClaimPath((a, a, b))

    assert first.claim_set == reordered.claim_set
    assert not first.congruent_to(reordered)


def test_abstraction_is_proper_claim_subset() -> None:
    ground = FormTerm.ground()
    a = FormTerm("a")
    b = FormTerm("b")
    smaller = DerivationClaimPath((ground, a))
    larger = DerivationClaimPath((ground, b, a, ground))

    assert smaller.abstracted_from(larger)
    assert not larger.abstracted_from(smaller)
    assert not smaller.abstracted_from(smaller)


def test_satisfiable_abstraction_edge_binds_root_and_model() -> None:
    ground = FormTerm.ground()
    a = FormTerm("a")
    b = FormTerm("b")
    smaller = DerivationClaimPath((ground, a))
    larger = DerivationClaimPath((ground, a, b))
    edge = SatisfiableAbstractionEdge(smaller, larger)

    assert edge.verify(lambda claim: claim in {ground, a, b})
    assert not edge.verify(lambda claim: claim != b)

    other_root = DerivationClaimPath((a, ground, b))
    assert not SatisfiableAbstractionEdge(smaller, other_root).verify(lambda _: True)


def test_empty_claim_path_is_rejected() -> None:
    try:
        DerivationClaimPath(())
    except ValueError as exc:
        assert "root claim" in str(exc)
    else:
        raise AssertionError("empty claim path was accepted")
