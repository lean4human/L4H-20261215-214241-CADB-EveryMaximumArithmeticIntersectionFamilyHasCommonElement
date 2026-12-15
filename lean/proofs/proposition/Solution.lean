import Target

/-!
The three pairs and the full set on three points form a maximum family without a common element.
The example is due to Alp Albayrak (2026).
-/

open Finset

/-- The three pairs and the full set. -/
def example3 : Finset (Finset ℕ) := {{1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}

theorem example3_progression : ∀ A ∈ example3, ∀ B ∈ example3, A ≠ B →
    ∃ a ∈ range 4, ∃ d ∈ range 4, ∃ l ∈ range 4, 0 < d ∧ 0 < l ∧
      A ∩ B = (range l).image fun j => a + j * d := by
  decide +kernel

theorem example3_family : IsArithInterSet 3 example3 := by
  refine ⟨by decide, fun A hA B hB hAB => ?_⟩
  obtain ⟨a, -, d, -, l, -, hd, hl, h⟩ := example3_progression A hA B hB hAB
  exact ⟨a, d, l, hd, hl, h⟩

/-- A family on three points in which distinct members meet has at most four members. -/
theorem card_le_four : ∀ F ∈ (Icc 1 3 : Finset ℕ).powerset.powerset,
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ≠ ∅) → F.card ≤ 4 := by
  decide +kernel

theorem family_card_le {F : Finset (Finset ℕ)} (hF : IsArithInterSet 3 F) : F.card ≤ 4 := by
  refine card_le_four F (mem_powerset.2 hF.1) fun A hA B hB hAB h => ?_
  obtain ⟨a, d, l, -, hl, he⟩ := hF.2 A hA B hB hAB
  have : a + 0 * d ∈ A ∩ B := by
    rw [he]
    exact mem_image_of_mem _ (mem_range.2 hl)
  rw [h] at this
  exact notMem_empty _ this

theorem max_three : maxArithInterCard 3 = 4 := by
  refine le_antisymm (csSup_le ⟨_, example3, example3_family, rfl⟩ ?_) (le_csSup ⟨4, ?_⟩
    ⟨example3, example3_family, by decide⟩)
  · rintro _ ⟨F, hF, rfl⟩
    exact family_card_le hF
  · rintro _ ⟨F, hF, rfl⟩
    exact family_card_le hF

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  obtain ⟨c, -, h⟩ := H 3 (by norm_num) example3 example3_family
    ((by decide : example3.card = 4).trans max_three.symm)
  have h1 := h {1, 2} (by decide)
  have h2 := h {1, 3} (by decide)
  have h3 := h {2, 3} (by decide)
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  omega
