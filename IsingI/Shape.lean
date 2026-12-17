module

public import IsingI.BubbleDefinition
public import IsingI.Shape.Definition
public import IsingI.Shape.Ordered
public import IsingI.Shape.Permutation

/-! Four-point comparison for all lattice configurations from the
uniform square bubble estimate. No assumption separates the sites. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.StatisticalMechanics

/-- The constant is independent of the positions and of all length
ratios. The upper bound uses only the finite switching identity. -/
theorem four_point_comparison_of_bubble (ν : CriticalState) (hb : UniformBubble ν) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P := by
  obtain ⟨C, hC, hB⟩ := hb
  obtain ⟨c, hc, h⟩ := Shape.ordered_comparison ν hC
  refine ⟨c, hc, ?_⟩
  intro x
  obtain ⟨y, hy, hD, hP⟩ := Shape.exists_ordered ν x
  simp only [Shape.minimumPairingProduct_eq, Shape.neg_spinFourthCumulant_eq, ← hD, ← hP]
  exact h y hy (hB _ (Shape.two_le_R y))

end IsingI
end
