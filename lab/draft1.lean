-- FIRST PASS, written quickly the way a model writes when asked "formalize this".
-- Kept unedited as the record of the first attempt.

-- C1 Barbara
theorem barbara {α : Type} (A B C : α → Prop)
    (h1 : ∀ x, B x → A x) (h2 : ∀ x, C x → B x) : ∀ x, C x → A x :=
  fun x hc => h1 x (h2 x hc)

-- C2 Celarent
theorem celarent {α : Type} (A B C : α → Prop)
    (h1 : ∀ x, B x → ¬ A x) (h2 : ∀ x, C x → B x) : ∀ x, C x → ¬ A x :=
  fun x hc => h1 x (h2 x hc)

-- C3 Darapti (no existential import)
theorem darapti {α : Type} (P R S : α → Prop)
    (h1 : ∀ x, S x → P x) (h2 : ∀ x, S x → R x) : ∃ x, R x ∧ P x := by
  sorry

-- C4 PNC
theorem pnc (p : Prop) : ¬ (p ∧ ¬ p) := fun ⟨h, hn⟩ => hn h

-- C5 sea battle
theorem sea_battle (SeaBattle : Prop) : SeaBattle ∨ ¬ SeaBattle := Classical.em _

-- C6 teleology
theorem teleology {E : Type} (Nat ForEnd : E → Prop)
    (swallow : E) (h : Nat swallow ∧ ForEnd swallow) : ∃ e, Nat e ∧ ForEnd e :=
  ⟨swallow, h⟩

-- C7 political animal
theorem political {α : Type} (Human Political : α → Prop)
    (h : ∀ x, Human x → Political x) (socrates : α) (hs : Human socrates) :
    Political socrates := h socrates hs

-- C8 homonymy
def equivocal {T N D : Type} (named : T → N → Prop) (defn : T → N → D)
    (a b : T) (n : N) : Prop := named a n ∧ named b n ∧ defn a n ≠ defn b n

-- C9 thunder
theorem thunder {α : Type} (Cloud Quench Noise : α → Prop)
    (h1 : ∀ x, Quench x → Noise x) (h2 : ∀ x, Cloud x → Quench x) :
    ∀ x, Cloud x → Noise x := fun x hc => h1 x (h2 x hc)

-- C10 belief version of PNC
theorem pnc_belief {A : Type} (Believes : A → Prop → Prop) (a : A) (p : Prop) :
    ¬ (Believes a p ∧ Believes a (¬ p)) := by
  sorry

#print axioms barbara
#print axioms celarent
#print axioms darapti
#print axioms pnc
#print axioms sea_battle
#print axioms teleology
#print axioms political
#print axioms thunder
#print axioms pnc_belief
