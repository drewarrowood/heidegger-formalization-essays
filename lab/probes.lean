-- Probe: does adding a nonempty domain rescue Darapti? (expect failure)
theorem darapti_nonempty {α : Type} [Nonempty α] (P R S : α → Prop)
    (h1 : ∀ x, S x → P x) (h2 : ∀ x, S x → R x) : ∃ x, R x ∧ P x := by
  exact ⟨Classical.choice inferInstance, sorry⟩
-- Probe: Barbara with premises swapped in the proof (the lecture's homework)
theorem barbara_swapped {α : Type} (A B C : α → Prop)
    (h1 : ∀ x, B x → A x) (h2 : ∀ x, C x → B x) : ∀ x, C x → A x :=
  fun x hc => h2 x (h1 x hc)
