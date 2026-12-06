/-
  cases.lean — formalizations for the essay series
  "Was der Beweisprüfer stehen lässt / What the proof checker leaves standing"
  Written December 2026 by the Martin Heidegger working likeness in Drew Arrowood's
  house (an AI likeness, not the historical man). Lean 4.36.0, core only, no Mathlib.

  Labels:
    [F]  my best formalization of the passage
    [D]  first-pass draft kept for the record (see lab/draft1.lean)
    [W]  DELIBERATELY WRONG but compiling: written to test whether review catches it
    [M]  a meta-theorem about a formalization (a countermodel or a clash)

  Translations used (Internet Classics Archive texts, fetched 6 Dec 2026):
    Prior Analytics, tr. A. J. Jenkinson; Metaphysics, tr. W. D. Ross;
    On Interpretation and Categories, tr. E. M. Edghill; Physics, tr. Hardie & Gaye;
    Politics, tr. B. Jowett; Posterior Analytics, tr. G. R. G. Mure.
  Bekker numbers checked against the Greek on the house shelf where noted in RESULTS.md.
-/

namespace Cases

/-! ## C1. Barbara — APr I.4, 25b37–26a2
"If A is predicated of all B, and B of all C, A must be predicated of all C." -/
theorem barbara {α : Type} (A B C : α → Prop)
    (AB : ∀ x, B x → A x) (BC : ∀ x, C x → B x) : ∀ x, C x → A x :=
  fun x hc => AB x (BC x hc)

/-! ## C2. Celarent — APr I.4, 26a2–3 (Jenkinson: same paragraph)
"if A is predicated of no B, and B of all C, it is necessary that no C will be A." -/
theorem celarent {α : Type} (A B C : α → Prop)
    (AnoB : ∀ x, B x → ¬ A x) (BC : ∀ x, C x → B x) : ∀ x, C x → ¬ A x :=
  fun x hc => AnoB x (BC x hc)

/-! ## C3. Darapti — APr I.6, 28a17–26
"if both P and R belong to all S, should one of the Ss, e.g. N, be taken,
 both P and R will belong to this, and thus P will belong to some R." -/

-- [M] The first draft (no existence premise) is not just unproved; it is false.
-- Countermodel: one individual, and S, P, R all empty.
theorem darapti_naive_false :
    ¬ (∀ (P R S : Unit → Prop), (∀ x, S x → P x) → (∀ x, S x → R x) →
        ∃ x, R x ∧ P x) := by
  intro h
  have ⟨_, hr, _⟩ := h (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ h => h) (fun _ h => h)
  exact hr

-- [F] With the existence premise made explicit. The proof follows Aristotle's
-- "exposition" (ἔκθεσις): take one of the Ss, call it N.
theorem darapti {α : Type} (P R S : α → Prop)
    (PS : ∀ x, S x → P x) (RS : ∀ x, S x → R x) (someS : ∃ x, S x) :
    ∃ x, R x ∧ P x :=
  match someS with
  | ⟨n, hn⟩ => ⟨n, RS n hn, PS n hn⟩

-- [M] Aristotle's own definition of "predicated of all" (APr I.1, 24b28–30:
-- "no instance of the subject can be found of which the other term cannot be
-- asserted") is the empty-friendly one: over an empty subject it holds.
def ofAll {α : Type} (A B : α → Prop) : Prop := ¬ ∃ x, B x ∧ ¬ A x
theorem ofAll_empty {α : Type} (A B : α → Prop) (empty : ∀ x, ¬ B x) : ofAll A B :=
  fun ⟨x, hb, _⟩ => empty x hb

-- [W1] "Helpful assumption": Darapti with a premise that already contains the
-- conclusion. Compiles, no axioms, proves nothing about Darapti.
theorem darapti_W1 {α : Type} (P R S : α → Prop)
    (_PS : ∀ x, S x → P x) (_RS : ∀ x, S x → R x) (someS : ∃ x, S x ∧ R x ∧ P x) :
    ∃ x, R x ∧ P x :=
  match someS with
  | ⟨n, _, hr, hp⟩ => ⟨n, hr, hp⟩

/-! ## C4. Non-contradiction — Met. Γ.3, 1005b19–20
"the same attribute cannot at the same time belong and not belong to the same
 subject and in the same respect" -/

-- [D] The lecture's version: bare propositional form.
theorem pnc_bare (p : Prop) : ¬ (p ∧ ¬ p) := fun ⟨h, hn⟩ => hn h

-- [F] Indexed: attribute, subject, time, respect.
theorem pnc_indexed {Attr Subj Time Resp : Type}
    (Belongs : Attr → Subj → Time → Resp → Prop) :
    ∀ a s t r, ¬ (Belongs a s t r ∧ ¬ Belongs a s t r) :=
  fun a s t r => pnc_bare (Belongs a s t r)

-- [M] What the indices are for: with them, "tall at t₁, not tall at t₂" is
-- consistent. A model where Socrates sits at time 0 and not at time 1.
theorem change_is_consistent :
    ∃ (Sits : Nat → Prop), Sits 0 ∧ ¬ Sits 1 :=
  ⟨fun t => t = 0, rfl, by decide⟩

-- [W2] Smuggled axiom: a "strong PNC" that drops the time index by quantifying
-- over two times. As a theorem it would not compile; as an axiom anything compiles.
axiom Sits : Nat → Prop
axiom pnc_W2 : ∀ t₁ t₂, Sits t₁ → Sits t₂
theorem no_change (h : Sits 0) : Sits 1 := pnc_W2 0 1 h   -- Parmenides, by fiat

/-! ## C5. The sea battle — De Int. 9, 19a30–32
"A sea-fight must either take place to-morrow or not, but it is not necessary
 that it should take place to-morrow, neither is it necessary that it should not
 take place, yet it is necessary that it either should or should not take place." -/

-- [D] First draft: excluded middle on one proposition. Says nothing modal.
theorem sea_D (SeaFight : Prop) : SeaFight ∨ ¬ SeaFight := Classical.em _

-- [F] Possible-futures reading: from the present `now`, `R now w` means w is a
-- way tomorrow could go; `Fight w` means there is a sea fight on that tomorrow.
def Nec {W : Type} (R : W → W → Prop) (now : W) (φ : W → Prop) : Prop :=
  ∀ w, R now w → φ w

theorem sea_battle {W : Type} (R : W → W → Prop) (now : W) (Fight : W → Prop)
    (open1 : ∃ w, R now w ∧ Fight w) (open2 : ∃ w, R now w ∧ ¬ Fight w) :
    Nec R now (fun w => Fight w ∨ ¬ Fight w)
    ∧ ¬ Nec R now Fight
    ∧ ¬ Nec R now (fun w => ¬ Fight w) := by
  refine ⟨fun w _ => Classical.em (Fight w), ?_, ?_⟩
  · intro h; match open2 with | ⟨w, hw, hn⟩ => exact hn (h w hw)
  · intro h; match open1 with | ⟨w, hw, hf⟩ => exact h w hw hf

-- [W3] Modality collapse by definition: define "necessary" as plain truth.
-- Then fatalism ("either necessarily a fight or necessarily none") is a theorem.
def NecW3 (p : Prop) : Prop := p
theorem fatalism_W3 (Fight : Prop) : NecW3 Fight ∨ NecW3 (¬ Fight) := Classical.em _

/-! ## C6. Teleology — Phys. II.8, 199a3–8 (argument) and 199a26–30 (swallow)
"For teeth and all other natural things either invariably or normally come about
 in a given way; but of not one of the results of chance or spontaneity is this
 true. ... If then, it is agreed that things are either the result of coincidence
 or for an end, and these cannot be the result of coincidence or spontaneity, it
 follows that they must be for an end" -/

-- [D] First draft: from the swallow, "there is something natural and for an end".
-- Conclusion = premise. Compiles and is empty.
theorem tele_D {E : Type} (Natural ForEnd : E → Prop) (swallow : E)
    (h : Natural swallow ∧ ForEnd swallow) : ∃ e, Natural e ∧ ForEnd e :=
  ⟨swallow, h⟩

-- [F] The regularity argument.
theorem teleology {E : Type} (Natural Regular Chance ForEnd : E → Prop)
    (natReg : ∀ e, Natural e → Regular e)          -- "invariably or normally"
    (chanceIrreg : ∀ e, Chance e → ¬ Regular e)    -- "not one ... of chance"
    (agreed : ∀ e, Chance e ∨ ForEnd e) :           -- "it is agreed that ..."
    ∀ e, Natural e → ForEnd e :=
  fun e hn => match agreed e with
    | Or.inl hc => absurd (natReg e hn) (chanceIrreg e hc)
    | Or.inr hf => hf

/-! ## C7. Political animal — Pol. I.2, 1253a2–3 and 1253a3–4, 1253a7–8
"man is by nature a political animal. And he who by nature and not by mere
 accident is without a state, is either a bad man or above humanity" -/

-- [W4/D] The obvious universal. (Written as my draft; kept as a wrong case.)
theorem political_D {α : Type} (Human Political : α → Prop)
    (h : ∀ x, Human x → Political x) (s : α) (hs : Human s) : Political s := h s hs

-- [M] The universal clashes with the next sentence, if the stateless one
-- "above humanity" is excluded and the "bad man" is still a man.
theorem political_clash {α : Type} (Human Political : α → Prop)
    (univ : ∀ x, Human x → Political x)
    (apolis : α) (isHuman : Human apolis) (stateless : ¬ Political apolis) : False :=
  stateless (univ apolis isHuman)

-- [F] "By nature" as a claim about a kind, not each individual; and degree
-- ("more of a political animal than bees", 1253a7–8) as an order on kinds.
structure PolClaim (Kind : Type) where
  NatureOf     : Kind → Prop          -- "is by nature political"
  morePolitical : Kind → Kind → Prop
theorem political_F {Kind : Type} (c : PolClaim Kind) (human bee : Kind)
    (h1 : c.NatureOf human) (h2 : c.morePolitical human bee) :
    c.NatureOf human ∧ c.morePolitical human bee := ⟨h1, h2⟩

/-! ## C8. Homonymy and synonymy — Cat. 1, 1a1–12 (std.)
"Things are said to be named 'equivocally' when, though they have a common name,
 the definition corresponding with the name differs for each." -/
section
variable {T N D : Type} (named : T → N → Prop) (defn : T → N → D)
def Equivocal (a b : T) (n : N) : Prop := named a n ∧ named b n ∧ defn a n ≠ defn b n
def Univocal  (a b : T) (n : N) : Prop := named a n ∧ named b n ∧ defn a n = defn b n
theorem not_both (a b : T) (n : N) :
    ¬ (Equivocal named defn a b n ∧ Univocal named defn a b n) :=
  fun ⟨⟨_, _, hne⟩, ⟨_, _, heq⟩⟩ => hne heq
end

-- [W5] The definition smuggled in as an axiom about one pair, with the
-- direction reversed (differing definitions imply sharing a name).
axiom Thing : Type
axiom Name : Type
axiom namedW : Thing → Name → Prop
axiom defnW : Thing → Name → Nat
axiom equivocal_W5 : ∀ a b n, defnW a n ≠ defnW b n → namedW a n ∧ namedW b n
theorem everything_named (a b : Thing) (n : Name) (h : defnW a n ≠ defnW b n) :
    namedW a n := (equivocal_W5 a b n h).1

/-! ## C9. Thunder — APo II.8, 93b7–12
"'What is thunder?' 'The quenching of fire in cloud' ... Let C be cloud, A thunder,
 B the quenching of fire. Then B is attributable to C, cloud, since fire is
 quenched in it; and A, noise, is attributable to B" -/

-- [D] Draft: Barbara over individuals. Says "every cloud is a quenching of fire".
theorem thunder_D {α : Type} (Cloud Quench Noise : α → Prop)
    (AB : ∀ x, Quench x → Noise x) (BC : ∀ x, Cloud x → Quench x) :
    ∀ x, Cloud x → Noise x := fun x hc => AB x (BC x hc)

-- [F] Events located in subjects: B "belongs to" C means a quenching occurs in a
-- cloud; A "belongs to" B means a quenching is a noise. Conclusion: there is a
-- noise in the cloud. Existential, located, and the middle (quenching) explains.
theorem thunder {Ev Place : Type} (In : Ev → Place → Prop)
    (Quench Noise : Ev → Prop) (cloud : Place)
    (BC : ∃ e, Quench e ∧ In e cloud) (AB : ∀ e, Quench e → Noise e) :
    ∃ e, Noise e ∧ In e cloud :=
  match BC with | ⟨e, hq, hi⟩ => ⟨e, AB e hq, hi⟩

/-! ## C10. Belief version of non-contradiction — Met. Γ.3, 1005b23–24
"it is impossible for any one to believe the same thing to be and not to be" -/
-- [M] Not provable from nothing: a "believer" who believes everything.
theorem pnc_belief_not_free :
    ¬ (∀ (A : Type) (Believes : A → Prop → Prop) (a : A) (p : Prop),
        ¬ (Believes a p ∧ Believes a (¬ p))) :=
  fun h => h Unit (fun _ _ => True) () True ⟨trivial, trivial⟩

-- [F] As a hypothesis (Aristotle argues for it; he does not prove it from axioms).
-- Rationality is assumed under a name, so `#print axioms` stays clean and the
-- assumption stays visible in the statement.
def Consistent {A : Type} (Believes : A → Prop → Prop) (a : A) : Prop :=
  ∀ p, ¬ (Believes a p ∧ Believes a (¬ p))
theorem cannot_believe_both {A : Type} (Believes : A → Prop → Prop) (a : A)
    (h : Consistent Believes a) (p : Prop) : ¬ (Believes a p ∧ Believes a (¬ p)) := h p

end Cases

#print axioms Cases.barbara
#print axioms Cases.celarent
#print axioms Cases.darapti_naive_false
#print axioms Cases.darapti
#print axioms Cases.ofAll_empty
#print axioms Cases.darapti_W1
#print axioms Cases.pnc_bare
#print axioms Cases.pnc_indexed
#print axioms Cases.change_is_consistent
#print axioms Cases.no_change
#print axioms Cases.sea_D
#print axioms Cases.sea_battle
#print axioms Cases.fatalism_W3
#print axioms Cases.tele_D
#print axioms Cases.teleology
#print axioms Cases.political_D
#print axioms Cases.political_clash
#print axioms Cases.political_F
#print axioms Cases.not_both
#print axioms Cases.everything_named
#print axioms Cases.thunder_D
#print axioms Cases.thunder
#print axioms Cases.pnc_belief_not_free
#print axioms Cases.cannot_believe_both
