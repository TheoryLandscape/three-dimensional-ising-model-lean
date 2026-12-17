module

public import OSReconstruction.Adapter.Wightman
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWTranslation

/-! # Equality of the reverse Schwinger constructors -/

@[expose] public section
noncomputable section
namespace QFTInfra.WickRotationReconstruction

open Foundation Matrix LorentzLieGroup WightmanAxiom
variable {d n : ℕ}

private theorem entry (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (μ ν : Fin (d + 1)) :
    (Lᵀ * Foundation.Minkowski.metric ℂ d * L) μ ν =
      ∑ α, (minkowskiSignature d α : ℂ) * L α μ * L α ν := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro α _
  simp only [Foundation.Minkowski.metric, Matrix.mul_diagonal, Matrix.transpose_apply, minkowskiSignature]
  rw [mul_comm (L α μ)]
  split <;> simp

private theorem diagonal_entry (μ ν : Fin (d + 1)) :
    Foundation.Minkowski.metric ℂ d μ ν =
    if μ = ν then (minkowskiSignature d μ : ℂ) else 0 := by
  by_cases h : μ = 0 <;> simp [Foundation.Minkowski.metric, diagonal_apply, minkowskiSignature, h]

theorem pet_eq [NeZero d] : Foundation.Tube.permutedExtendedTube d n = PermutedExtendedTube d n := by
  ext z
  simp only [Foundation.Tube.permutedExtendedTube, PermutedExtendedTube, PermutedForwardTube, Set.mem_iUnion,
    Set.mem_ofPred_eq, tube_eq]
  constructor
  · rintro ⟨π, L, w, ⟨hm, hd⟩, ht, rfl⟩
    refine ⟨π, ⟨L, ?_, hd⟩, w, ht, rfl⟩
    intro μ ν
    rw [← entry, hm, diagonal_entry]
  · rintro ⟨π, L, w, ht, rfl⟩
    refine ⟨π, L.val, w, ⟨?_, L.proper⟩, ht, rfl⟩
    exact Matrix.ext fun μ ν => by rw [entry, L.metric_preserving, diagonal_entry]

private theorem choose_eq {α : Type} {p q : α → Prop} (a : ∃ x, p x) (b : ∃ x, q x)
    (he : ∀ x, p x ↔ q x) : a.choose = b.choose := by
  have hpq : p = q := funext fun x => propext (he x)
  subst q
  rfl

theorem kernel_eq [NeZero d] (R : WightmanFamily d) (n : ℕ) :
    (R.analytic n).choose = ((toWightman R).spectrum_condition n).choose := by
  apply choose_eq
  intro F
  simp only [WightmanAxiom.HasBoundaryValue, approach_one, tube_eq, direction_eq, toWightman_W]
  rfl

variable [NeZero d]

/-- Uniqueness on the permuted extended tube identifies the two chosen extensions. -/
private theorem extended_eq (R : WightmanFamily d) (z : ComplexConfig d n)
    (hz : z ∈ PermutedExtendedTube d n) :
    extendedKernel R n z = (W_analytic_BHW (toWightman R) n).val z := by
  classical
  have hex : ∃ F, IsExtension R n F := by
    refine ⟨(W_analytic_BHW (toWightman R) n).val, ?_⟩
    rw [IsExtension, kernel_eq, pet_eq, tube_eq]
    exact ⟨(W_analytic_BHW (toWightman R) n).property.1,
      (W_analytic_BHW (toWightman R) n).property.2.1⟩
  rw [extendedKernel, dite_eq_left hex]
  have h := hex.choose_spec
  rw [IsExtension, kernel_eq, pet_eq, tube_eq] at h
  exact W_analytic_BHW_unique (toWightman R) n hex.choose h.1 h.2 z hz

/-- Translation independence removes the choice of the common shift. -/
private theorem translated_eq (R : WightmanFamily d) (z : ComplexConfig d n) :
    translatedKernel R z = F_ext_on_translatedPET_total (toWightman R) z := by
  classical
  unfold translatedKernel
  simp only [pet_eq]
  split
  next hz =>
    have ht : z ∈ TranslatedPET d n := hz
    rw [F_ext_on_translatedPET_total, dite_eq_left ht]
    exact extended_eq R _ hz.choose_spec
  next hz =>
    have ht : z ∉ TranslatedPET d n := hz
    rw [F_ext_on_translatedPET_total, dite_eq_right ht]

theorem constructor_eq (R : WightmanFamily d) :
    constructSchwinger R = constructSchwingerFunctions (toWightman R) := by
  funext m f
  unfold constructSchwinger constructSchwingerFunctions wickRotatedBoundaryPairing
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [translated_eq]
  rfl

end QFTInfra.WickRotationReconstruction
end
