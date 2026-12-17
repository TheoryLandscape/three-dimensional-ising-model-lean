module

public import QFTModel.Ising3D.StatisticalMechanics.Definition.Bubble
import IsingI.Bubble
import IsingI.StatisticalMechanics
import IsingI.Gap

/-! Uniform lattice estimates in the critical free state. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics

open Filter
open scoped Topology

/-- SM1. Both box sums use the two-point function based at the origin. -/
theorem square_bubble (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      c * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 ≤ bubbleDiagram ν r ∧
      bubbleDiagram ν r ≤ C * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 :=
  IsingI.square_bubble ν

/-- SM2. The comparison includes configurations with coincident sites. -/
theorem four_point_comparison (ν : CriticalState) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P :=
  IsingI.four_point_comparison ν

/-- SM3. The positive constant may depend on the fixed quartet. -/
theorem fourth_cumulant_gap (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f :=
  IsingI.fourth_cumulant_gap ν f

end QFTModel.Ising3D.StatisticalMechanics
