module

public import QFTInfra.WickRotationReconstruction.Definition
public import OSReconstruction.Specification

/-! # Wightman data in the QFT and reconstruction conventions -/

@[expose] public section
noncomputable section

namespace QFTInfra.WickRotationReconstruction

open Matrix Foundation WightmanAxiom

variable {d n : ℕ} [NeZero d]

omit [NeZero d] in
private theorem square_eq (x : Point d) :
    Minkowski.square x = MinkowskiSpace.minkowskiNormSq d x := by
  simp [Minkowski.square, Minkowski.metric, MinkowskiSpace.minkowskiNormSq,
    MinkowskiSpace.minkowskiInner, MinkowskiSpace.metricSignature, mulVec, dotProduct,
    diagonal_apply, mul_comm]

omit [NeZero d] in
private theorem cone_eq : Minkowski.closedFutureCone d = ForwardMomentumCone d := by
  ext x
  simp only [Minkowski.closedFutureCone, ForwardMomentumCone, MinkowskiSpace.ClosedForwardLightCone,
    MinkowskiSpace.ForwardLightCone, MinkowskiSpace.IsCausal, MinkowskiSpace.timeComponent,
    Set.mem_ofPred_eq, square_eq, and_comm]

theorem direction_eq : @Tube.ForwardDirection d n = InForwardCone d n := by
  funext y
  simp only [Tube.ForwardDirection, InForwardCone, Minkowski.openFutureCone,
    InOpenForwardCone, Set.mem_ofPred_eq, square_eq]
  rfl

theorem tube_eq : Tube.forwardTube d n = _root_.ForwardTube d n := by
  ext z
  simp only [Tube.forwardTube, Set.mem_ofPred_eq, direction_eq, InForwardCone, ForwardTube]
  apply forall_congr'
  intro k
  split <;> simp [Complex.sub_im]

omit [NeZero d] in
theorem approach_one (x y : Config d n) :
    approach x y 1 = fun k μ => (x k μ : ℂ) + (y k μ : ℂ) * Complex.I := by
  funext k μ
  simp [approach]

theorem analytic_iff (W : NPointFamily d) :
    ForwardAnalyticity W ↔ ForwardTubeAnalyticityCompactSubset d W := by
  simp only [ForwardAnalyticity, ForwardTubeAnalyticityCompactSubset, HasBoundaryValue,
    approach_one, tube_eq, direction_eq]
  rfl

theorem spectral_iff (W : NPointFamily d) :
    SpectralSupport W ↔ SpectralConditionDistribution d W := by
  simp only [SpectralSupport, cone_eq]
  constructor
  · intro h n
    obtain ⟨w, hc, hl, hr, hs⟩ := h n
    refine ⟨w, hc, hl, ?_, hs⟩
    intro f
    obtain ⟨g, hg, hwg⟩ := hr f
    have heq : g = diffVarReduction d n f := by ext ξ; exact hg ξ
    exact heq ▸ hwg
  · intro h n
    obtain ⟨w, hc, hl, hr, hs⟩ := h n
    refine ⟨w, hc, hl, ?_, hs⟩
    intro f
    exact ⟨diffVarReduction d n f, (fun _ => rfl), hr f⟩

omit [NeZero d] in
theorem locality_iff (W : NPointFamily d) :
    AdjacentLocality W ↔ IsAdjacentLocallyCommutativeWeak d W := by
  simp only [AdjacentLocality, Minkowski.Spacelike, square_eq]
  rfl

/-- Keep the original distributions and supply the witnesses expected by reconstruction. -/
def toWightman (R : WightmanFamily d) : WightmanFunctions d where
  W := R.W
  linear := R.axioms.linear
  tempered := R.axioms.tempered
  normalized := R.axioms.normalized
  hermitian := R.axioms.hermitian
  translation_invariant := R.axioms.invariant.1
  lorentz_covariant := fun m L =>
    R.axioms.invariant.2 m L.val ⟨⟨L.property.1, L.property.2.1⟩, L.property.2.2⟩
  positive_definite := fun F => R.axioms.positive ⟨F.funcs, F.bound, F.bound_spec⟩
    (fun n m => (F.funcs n).conjTensorProduct (F.funcs m)) (fun _ _ _ => rfl)
  locally_commutative := (locality_iff _).mp R.axioms.locality
  cluster := by
    intro n m f g ε hε
    obtain ⟨r, hr, h⟩ := R.axioms.cluster n m f g ε hε
    refine ⟨r, hr, ?_⟩
    intro a ha hlarge ga hga
    exact h a ha hlarge ga hga (f.tensorProduct ga) (fun _ => rfl)
  spectral_support := (spectral_iff _).mp R.axioms.spectral
  spectrum_condition := (analytic_iff _).mp R.analytic

/-- Express the reconstruction data as scalar Wightman axioms on the same family. -/
def ofWightman (R : WightmanFunctions d) : WightmanFamily d where
  W := R.W
  axioms := {
    linear := R.linear
    tempered := R.tempered
    normalized := R.normalized
    hermitian := R.hermitian
    invariant := ⟨R.translation_invariant, fun m L h =>
      R.lorentz_covariant m ⟨L, h.1.1, h.1.2, h.2⟩⟩
    positive := by
      intro F H hH
      have heq : H = fun n m => (F.funcs n).conjTensorProduct (F.funcs m) := by
        funext n m
        ext x
        exact hH n m x
      rw [heq]
      exact R.positive_definite ⟨F.funcs, F.bound, F.bound_spec⟩
    locality := (locality_iff _).mpr R.locally_commutative
    cluster := by
      intro n m f g ε hε
      obtain ⟨r, hr, h⟩ := R.cluster n m f g ε hε
      refine ⟨r, hr, ?_⟩
      intro a ha hlarge ga hga t ht
      have heq : t = f.tensorProduct ga := by ext x; exact ht x
      rw [heq]
      exact h a ha hlarge ga hga
    spectral := (spectral_iff _).mpr R.spectral_support }
  analytic := (analytic_iff _).mpr R.spectrum_condition

@[simp] theorem toWightman_W (R : WightmanFamily d) : (toWightman R).W = R.W := rfl

@[simp] theorem ofWightman_W (R : WightmanFunctions d) : (ofWightman R).W = R.W := rfl

theorem pair_iff (S : OsterwalderSchraderAxiom.SchwingerFamily d) (W : NPointFamily d) :
    IsWickPair S W ↔ IsWickRotationPair S W := by
  simp only [IsWickPair, IsWickRotationPair, HasBoundaryValue, tube_eq, direction_eq]
  rfl

end QFTInfra.WickRotationReconstruction
end
