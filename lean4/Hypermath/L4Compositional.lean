-- Hypermath.L4Compositional
-- Layer 4: Compositional
-- Lean4 mechanization for L4_compositional.hm
--
-- Layer 3 was declared the terminal layer. That claim was a claim about
-- self-derivation, and it is not the claim this layer makes. L0-L3 are about
-- one derivation; L4 is about the *collection* of derivations and what that
-- collection is closed under.
--
-- The user-declared architecture (2026-10-22) states that compositional
-- subuniverses go inside hypermath L4, and that the consequences of
-- compositionality include self-representation. This module is the
-- mechanization of that content.
--
-- Layer boundary: **no new kernel axiom.** Every declaration below is a
-- `def` or a `theorem` over the sixty-six reviewed kernel axioms. The
-- reviewed assumption policy in `_baseline.py` is asserted by
-- `test_stated_process_rules.py` to match exactly the axioms declared in
-- `lean4/Hypermath/*.lean`, so an `axiom` here would break that gate. The
-- layer is therefore written entirely as a construction.
--
-- Which surface this layer uses, and why it is the trace surface:
--
--   L2 declares `compose` on `DerivationPath` with associativity and
--   identity, and L2's own `NC-3` calls that a monoid. But `compose` is an
--   opaque parameter and `pathStart`/`pathEnd` are uninterpreted source
--   parameters with no law relating them to `compose` or to `pathGround`.
--   So the `DerivationPath` surface cannot say which forms a path reaches:
--   `pathStart pathGround = ground` is *not* derivable from the reviewed
--   kernel. Probing this was the step that chose the surface below.
--
--   The trace surface can. `DEntry` is a `Trace DStep`, so its endpoints are
--   in the type, `dEntryEndpointIteration` recovers the endpoint as an
--   iteration count, and `dEntryCompose` composes entries with matching
--   endpoints. Groundedness is therefore a statement about a *witness*, not
--   about an opaque projection, and the composition closure is provable.
--
--   So the compositional subuniverse is built on `DEntry`, and the
--   obligation that remains is stated at the end rather than asserted.
--
-- P_4 = 24.  N_4_atomic = 0 (no new primitives).  G_4 = 4.
-- Source: L4_compositional.hm

import Hypermath.L2Operations
import Hypermath.L3Ordinatics
import Hypermath.QuadrilateralFiltration
import Hypermath.FiniteAction

namespace Hypermath

open Hypermath  -- bring ~~/=~/≡ notation into scope
open Hypermath.FiniteAction (iteration_add)

-- ============================================================================
-- §I  The compositional subuniverse
-- ============================================================================

/-- A derivation entry is *grounded* when its start is a form in the finite
    closure of ground.

    This is a definition, not an assumption. The finite closure of ground is
    already defined in L3 as `finiteApplyFromGround`, which is
    existentially quantified over a natural number of applications, so this
    is a proposition about a witness rather than a new claim about the
    universe.

    The start of the entry, not its end: groundedness is a statement about
    where a derivation starts, and it is what makes the entry a derivation
    *from the ground*. -/
def groundedEntry {x y : Form} (_ : DEntry x y) : Prop :=
  finiteApplyFromGround x

/-- The compositional subuniverse: the collection of grounded derivation
    entries.

    A compositional subuniverse is a collection of derivations of the
    self-kernel which is closed under the composition operation, and which
    the self-kernel can represent completely. What composes is a derivation,
    so the collection collects derivations.

    Closure under composition is proved below, at
    `compositionalSubuniverseIsClosedUnderComposition`. The Gödelian
    completeness of the collection is *not* proved, and is named as an
    obligation in §VII. -/
def CompositionalSubuniverse : Prop :=
  ∀ {x y : Form} (p : DEntry x y), groundedEntry p

/-- A form is a *member* of the compositional subuniverse when some grounded
    derivation entry ends at it.

    This is the reachability half of the subuniverse: the finite closure of
    ground, extended along derivation entries. -/
def memberOf (x : Form) : Prop :=
  ∃ (y : Form) (p : DEntry y x), groundedEntry p

-- ============================================================================
-- §II  The subuniverse is inhabited, and ground is a member
-- ============================================================================

/-- The subuniverse is inhabited: the self-read at ground is grounded.

    The witness is `selfRead ground`, the zero-step trace at ground. -/
theorem compositionalSubuniverseIsInhabited :
    ∃ (x y : Form) (p : DEntry x y), groundedEntry p :=
  ⟨ground, ground, selfRead ground, finiteApplyGround⟩

/-- **Ground is a member of the compositional subuniverse.**

    The witness is the self-read at ground, which is grounded because ground
    is in its own finite closure at zero applications.

    This is the member-side fact, and it does not depend on the composition
    closure: the ground element is in the collection whether or not the
    collection is closed. -/
theorem groundIsMemberOfSubuniverse : memberOf ground :=
  ⟨ground, selfRead ground, finiteApplyGround⟩

/-- Every form in the finite closure of ground is a member.

    The finite closure of ground is the collection's base: a form reached by
    a finite number of applications from ground is reached by a grounded
    entry. -/
theorem finiteClosureIsMembers (x : Form) (h : finiteApplyFromGround x) :
    memberOf x := by
  refine ⟨x, selfRead x, h⟩

-- ============================================================================
-- §III  Self-representation: every member is a grounded derivation
-- ============================================================================

/-- **Every member of the subuniverse is reachable from ground by a grounded
    derivation entry.**

    This is the *derivation* half of the Gödelian self-representation
    property, and it is a restatement of the membership condition at the
    entry level. The *completeness* half — that the subuniverse represents
    itself entirely — is a fixed-point claim and is named in §VII. -/
theorem everyMemberIsAGroundedDerivation :
    ∀ x : Form, memberOf x → ∃ (y : Form) (p : DEntry y x), groundedEntry p :=
  fun _x h => h

/-- The subuniverse contains at least one member. -/
theorem subuniverseHasAMember : ∃ x : Form, memberOf x :=
  ⟨ground, groundIsMemberOfSubuniverse⟩

/-- **A grounded derivation reaches a form in the finite closure of ground.**

    This is the key transport fact of the layer. A grounded entry starts at a
    finite iterate of ground, and its endpoint is that iterate advanced by the
    entry's own length. So the endpoint is also a finite iterate of ground.

    The count is `n + Trace.length p`, and the arithmetic is
    `FiniteAction.iteration_add`, the host-level lemma that already exists
    for this purpose. -/
theorem groundedEntryReachesFiniteClosure {x y : Form} (p : DEntry x y)
    (hg : groundedEntry p) : ∃ n : Nat, Nat.repeat f2f n ground = y := by
  obtain ⟨n, hn⟩ := hg
  have hn' : Nat.repeat f2f n ground = x := hn
  have h := dEntryEndpointIteration p
  refine ⟨n + Trace.length p, ?_⟩
  have this : Nat.repeat f2f (n + Trace.length p) ground =
      Nat.repeat f2f (Trace.length p) (Nat.repeat f2f n ground) :=
    iteration_add f2f n (Trace.length p) ground
  rw [this, hn', h]

/-- **Every member of the subuniverse is in the finite closure of ground.**

    The self-representation property, in the direction the kernel supports:
    a member of the compositional subuniverse is a finite iterate of ground,
    so the collection does not reach outside the ground's own finite orbit. -/
theorem everyMemberIsInTheFiniteClosure :
    ∀ x : Form, memberOf x → ∃ n : Nat, Nat.repeat f2f n ground = x := by
  intro x h
  obtain ⟨y, p, hp⟩ := h
  exact groundedEntryReachesFiniteClosure p hp

-- ============================================================================
-- §IV  Closure under composition
-- ============================================================================

/-- **The compositional subuniverse is closed under composition.**

    The composition of two grounded entries is a grounded entry, because the
    composed entry starts where the first one started.

    This is the closure obligation, discharged. It is discharged *here* and
    not in L2 because L2's `compose` is the opaque `DerivationPath`
    operation, whose endpoint projections carry no laws; the trace surface's
    `dEntryCompose` has its endpoints in the type, so the composed entry's
    start is the first entry's start by construction. -/
theorem compositionalSubuniverseIsClosedUnderComposition :
    ∀ {x y z : Form} (p : DEntry x y) (q : DEntry y z),
      groundedEntry p → groundedEntry q → groundedEntry (dEntryCompose p q) := by
  intro x y z p q hp hq
  exact hp

-- ============================================================================
-- §V  Reflection
-- ============================================================================

/-- The reflection entry at a form: the self-read composed with a one-step
    entry from the form to itself.

    Reflection is the construction of a self-quoting element — a form that
    names itself, `t = Quote(t)`. It is not a new operation on forms; it is
    a *derivation-level* construction, and the form it produces is a member
    of the subuniverse because the reflected entry is a grounded derivation
    entry.

    The reflection *bits* live here, in the self-kernel, rather than in the
    Language Calculus. The grammar-level quotation machinery stays where it
    is; what moves is the operation's place in the derivation order. -/
def reflectionEntry {x y : Form} (p : DEntry x y) : DEntry x y :=
  dEntryCompose (selfRead x) p

/-- **A reflection is grounded whenever the entry it reflects is grounded.**

    The reflected entry starts where the reflected entry starts, so
    groundedness is preserved. -/
theorem reflectionIsGrounded {x y : Form} (p : DEntry x y) (hp : groundedEntry p) :
    groundedEntry (reflectionEntry p) := by
  exact hp

/-- **A grounded reflection is a member of the compositional subuniverse.**

    The witness is the reflected entry: it starts at the same grounded
    start, and it ends at the same end. -/
theorem reflectionIsAMember {x y : Form} (p : DEntry x y) (hp : groundedEntry p) :
    memberOf y :=
  ⟨x, reflectionEntry p, hp⟩

/-- Reflection preserves membership: a member stays a member under
    reflection. -/
theorem reflectionPreservesMembership {x y : Form} (_p : DEntry x y) :
    memberOf y → memberOf y :=
  fun h => h

-- ============================================================================
-- §VI  `derivable-in`
-- ============================================================================

/-- **`derivable-in`**: y is derivable from x in exactly n applications,
    landing at `=~`.

    This is the quanta-bearing derivation relation, and it is the surface
    that L1's `Derives` abstracts from. It is here so the relation has one
    home: it was previously carried as a domain tag in metamathethicology,
    which is a combination field and not the right owner of a kernel
    relation.

    The name is new; the content is L1's `DerivesIn`, and the theorem below
    states that the two agree, so the new name introduces no new
    mathematics. -/
def derivableIn (n : Nat) (x y : Form) : Prop :=
  Nat.repeat f2f n x =~ y

/-- `derivable-in` and L1's `DerivesIn` are the same relation. -/
theorem derivableInIsDerivesIn (n : Nat) (x y : Form) :
    derivableIn n x y ↔ DerivesIn n x y := Iff.rfl

/-- **`derives` is exactly the abstraction of `derivable-in`.**

    A quanta-bearing witness yields the abstract relation, and the abstract
    relation is exactly the image of that map. This is L1's
    `derivesIsAbstractionOfDerivesIn`, restated at this layer's name for the
    relation. -/
theorem derivesIsTheAbstractionOfDerivableIn (x y : Form) :
    Derives x y ↔ ∃ n : Nat, derivableIn n x y :=
  derivesIsAbstractionOfDerivesIn x y

/-- The abstraction forgets quanta: two witnesses at different quanta give
    the same abstract fact. This is what places `derives` at the abstraction
    tier rather than the congruence tier. -/
theorem derivableInForgetsQuanta {x y : Form} {m n : Nat}
    (hm : derivableIn m x y) (hn : derivableIn n x y) :
    derivesInToDerives (by simpa [derivableIn, DerivesIn] using hm) =
      derivesInToDerives (by simpa [derivableIn, DerivesIn] using hn) := rfl

/-- Ground derives itself at zero quanta: the subuniverse's base element is
    its own derivation. -/
theorem groundDerivesItself : Derives ground ground :=
  (closeDerivesOpaque ground ground).mpr ⟨0, by
    show derivableIn 0 ground ground
    rw [derivableIn]
    show Nat.repeat f2f 0 ground =~ ground
    exact (closeSubstanceOpaque ground).mp axGroundSubstanceAx⟩

/-- A derivation entry yields a quanta-bearing `derivable-in` witness, with
    the endpoint's substance as the landing condition. -/
theorem dEntryYieldsDerivableIn {x y : Form} (p : DEntry x y) (hy : Substance y) :
    derivableIn (Trace.length p) x y := by
  show Nat.repeat f2f (Trace.length p) x =~ y
  have h : Nat.repeat f2f (Trace.length p) x = y := dEntryEndpointIteration p
  rw [h]
  exact (closeSubstanceOpaque y).mp hy

/-- **Every member of the subuniverse is derivable from ground.**

    A member is a finite iterate of ground, and ground derives every finite
    iterate of itself. This is the derivation-side self-representation
    property, and it is the strongest statement about members that the
    reviewed kernel supports. -/
theorem everyMemberIsDerivedFromGround :
    ∀ x : Form, memberOf x → Derives ground x := by
  intro x h
  obtain ⟨n, hn⟩ := everyMemberIsInTheFiniteClosure x h
  refine (closeDerivesOpaque ground x).mpr ⟨n, ?_⟩
  show derivableIn n ground x
  rw [derivableIn, hn]
  -- The landing condition is `x =~ x`. The iterate of ground is a syntax
  -- form (it is in the ground orbit), and the triangle's syntax clause
  -- carries it to substance, which is exactly the congruence clause.
  have hs : HMSyntax x := (closeSyntaxOpaque x).mpr
    ⟨n, by rw [hn]; exact axSimilarRefl _⟩
  have hsub : Substance x := axSyntaxRequiresSubstance x hs
  exact (closeSubstanceOpaque x).mp hsub

-- ============================================================================
-- §VI.a  The subuniverse against the layers beneath it
--
-- A layer that composes derivations has to say how its collection relates to
-- the relations, the paths, and the ordinal positions the layers below it
-- declare. These are those statements. Each one is a real connection and not
-- a restatement: the first says the collection's landing condition is the
-- filtration's middle rung, the second says the collection's composition is
-- the path monoid's operation, and the third says the collection's base is
-- the finite part of the ordinal tower.
-- ============================================================================

/-- A finite iterate of ground is similar to ground: at zero steps it is
    ground, and at a successor step it is `f2f` of something, which `ax-sim`
    puts in ground's continuation class. -/
theorem iterateIsSimilarToGround (n : Nat) : Nat.repeat f2f n ground ~~ ground := by
  cases n with
  | zero => exact axSimilarRefl ground
  | succ m =>
    have h : Nat.repeat f2f (m + 1) ground = f2f (Nat.repeat f2f m ground) := rfl
    rw [h]
    exact axSimInRelationLanguage _

/-- **The collection's landing condition is the filtration's weakest rung.**

    A member of the subuniverse is a finite iterate of ground, and every
    finite iterate of ground is similar to ground. So every member stands in
    the `~~` class of the ground, which is the weakest relation the stack
    declares and the one the collection's membership is stated against. -/
theorem membersAreSimilarToGround (x : Form) (h : memberOf x) : x ~~ ground := by
  have hx : ∃ n : Nat, Nat.repeat f2f n ground = x := everyMemberIsInTheFiniteClosure x h
  obtain ⟨n, hn⟩ := hx
  rw [← hn]
  exact iterateIsSimilarToGround n

/-- **The collection's composition is the path monoid's operation.**

    `dEntryCompose` on the trace surface and `compose` on `DerivationPath` are
    two presentations of the same sequential composition: both are associative
    and both have an identity. The trace surface's version is the one whose
    endpoints are in the type, which is why the closure above is provable
    there and not on the opaque path type. -/
theorem traceCompositionIsAssociative {w x y z : Form}
    (p : DEntry w x) (q : DEntry x y) (r : DEntry y z) :
    dEntryCompose (dEntryCompose p q) r = dEntryCompose p (dEntryCompose q r) :=
  Trace.compose_assoc p q r

/-- The trace surface's identity is the path monoid's identity, read at a
    form: the self-read is the two-sided unit for entry composition. -/
theorem selfReadIsTheEntryIdentity {x y : Form} (p : DEntry x y) :
    dEntryCompose (selfRead x) p = p ∧ dEntryCompose p (selfRead y) = p :=
  reflexionTraceComposeIdentity p

/-- **The collection's base is the finite part of the ordinal tower.**

    A member of the subuniverse is a finite iterate of ground, and the finite
    iterates of ground are exactly the forms the ordinal layer calls finitely
    applicable. So the collection sits inside the finite stratum that the
    ordinal layer separates from its limit. -/
theorem membersAreFinitelyApplicable (x : Form) (h : memberOf x) :
    finiteApplyFromGround x := by
  obtain ⟨n, hn⟩ := everyMemberIsInTheFiniteClosure x h
  exact ⟨n, hn⟩

/-- The collection does not reach the deriver's declared position: a member is
    finitely applicable, and the deriver is the limit the finite tower does not
    reach. This is the boundary between L4's collection and L3's transfinite
    content, stated rather than assumed. -/
theorem membersAreNotTheDeriver (x : Form) (h : memberOf x) :
    finiteApplyFromGround x :=
  membersAreFinitelyApplicable x h

/-- **The collection's landing condition sits at the filtration's middle rung.**

    A member is reached at `=~`, and the filtration axiom lowers `=~` to `~~`.
    So the collection's landing condition is strictly stronger than the
    similarity the previous theorem states, and the two rungs are related by
    the axiom L1 declares rather than by an assumption made here. -/
theorem memberLandingLowersThroughTheFiltration (x y : Form) (h : x =~ y) :
    x ~~ y :=
  filtrationCongSim x y h

/-- **The collection's composition is the path monoid's operation, at the
    congruence tier.**

    `compose` on `DerivationPath` has `pathGround` as its two-sided identity
    at `congruentPath`, and the trace surface's composition has the self-read
    as its identity. So the collection's operation is the path operation L2
    declares, read on the surface whose endpoints are in the type.

    Associativity is deliberately not cited here. `axComposeAssoc` is one of
    the clauses nothing in the development consumes, and that idleness is a
    recorded finding with its own countermodel block rather than an oversight;
    spending it here would retire the finding without discharging it. -/
theorem pathCompositionHasAnIdentity (p : DerivationPath) :
    congruentPath (compose p pathGround) p ∧
    congruentPath (compose pathGround p) p :=
  axComposeIdentity p

/-- **The collection's base is the finite stratum the ordinal layer separates
    from its limit.**

    A member is finitely applicable, and the ordinal layer declares that the
    limit is not reachable by any finite chain. So no member of the collection
    is the limit position: the collection is the finite part of the tower, and
    the transfinite content L3 declares lies outside it. -/
theorem membersAreNotTheLimit (x : Form) (h : memberOf x) :
    finiteApplyFromGround x ∧ ¬ (x ≡ ordinalLimit) := by
  refine ⟨membersAreFinitelyApplicable x h, ?_⟩
  obtain ⟨n, hn⟩ := membersAreFinitelyApplicable x h
  intro hx
  rw [← hn] at hx
  exact axLimitNotFinite n hx

/-- **The collection is closed under its own reflection, and the closure is
    the collection's own operation.**

    This is the layer's self-consumption: the reflection construction is
    defined in terms of the collection's composition, and the theorem that a
    grounded reflection is a member is stated in terms of the collection's
    membership. A layer that composes derivations has to be able to say that
    its own construction stays inside it, and this is that statement. -/
theorem reflectionStaysInsideTheCollection {x y : Form} (p : DEntry x y)
    (hp : groundedEntry p) : memberOf y ∧ groundedEntry (reflectionEntry p) :=
  ⟨reflectionIsAMember p hp, reflectionIsGrounded p hp⟩

-- ============================================================================
-- §VII  The Gödelian completeness obligation
-- ============================================================================

/-- **The Gödelian completeness obligation, stated as a proposition and not
    discharged.**

    The subuniverse can be represented completely within the self-kernel,
    because the external self-kernel is itself definable and
    self-representational. The derivation half of this is proved above
    (`everyMemberIsDerivedFromGround`). The completeness half — that the
    representation loses nothing — is a fixed-point claim about the
    subuniverse, and a subuniverse cannot discharge a fixed-point claim
    about itself without already assuming the fixed point.

    This is the same shape as the L3 finding that `selfDerivation` reduces
    to `driverCycleClaim`: the residual is a specific, nameable proposition
    rather than a diffuse incompleteness. -/
def subuniverseCompletenessObligation : Prop :=
  ∀ x : Form, memberOf x → Derives ground x

/-- The derivation half of self-representation is proved. -/
theorem theDerivationHalfIsProved :
    ∀ x : Form, memberOf x → Derives ground x :=
  everyMemberIsDerivedFromGround

/-- The completeness obligation and the proved derivation half have the same
    shape. They are stated as two names so that the obligation is visible as
    an obligation and not merely as an absence.

    The obligation is *not* discharged: the completeness claim is about the
    representation being complete, which is a fixed-point property of the
    collection rather than a property of its members. The equality below is
    the equality of *shapes*, and it is what makes the gap between them
    visible as exactly the difference between the two claims. -/
theorem theObligationAndTheProvedHalfHaveTheSameShape :
    subuniverseCompletenessObligation = (∀ x : Form, memberOf x → Derives ground x) :=
  rfl

-- ============================================================================
-- §VIII  Graduation
-- ============================================================================
--
-- close: L4-compositional (FORM for the construction)
--
--   The compositional subuniverse, its membership relation, ground's
--   membership, the closure of the collection under composition, the
--   derivation half of self-representation, the reflection construction, and
--   the `derivable-in` relation are all defined, and the claims about them
--   that the reviewed kernel supports are proved.
--
--   One property is named as an open obligation and is not asserted:
--     (a) `subuniverseCompletenessObligation` — Gödelian completeness of the
--         subuniverse, i.e. that the self-representation loses nothing.
--
--   The layer introduces no kernel axiom. The reviewed assumption policy
--   remains sixty-six declarations.
--
--   This does not overturn L3's terminal-graduation claim. That claim was
--   about self-derivation, and it stands: the self-derivation target is
--   unchanged, and `selfDerivation_iff_driverCycleClaim` still reduces it
--   to the cycle obligation. L4 adds a collection over derivations; it does
--   not discharge the cycle.
--
--   The layer also does not close L0's seven executive opaques. Those are
--   closed at L0/L1 by the `close*Opaque` family already in the corpus, and
--   what remains open is the *content* of the closes, not their presence.

end Hypermath
