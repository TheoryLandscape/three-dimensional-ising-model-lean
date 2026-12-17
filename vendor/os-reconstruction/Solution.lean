module

public import QFTInfra.WickRotationReconstruction.Definition
public import QFTInfra.OsterwalderSchraderAxiom.LinearGrowth
public import QFTInfra.WightmanAxiom.LinearGrowth

public import OSReconstruction.Adapter.Continuation
public import OSReconstruction.Adapter.Euclidean
public import OSReconstruction.Wightman.Reconstruction.Main

/-! # Osterwalder–Schrader reconstruction in the QFT conventions -/

@[expose] public section
namespace QFTInfra.WickRotationReconstruction

open QFTInfra.Foundation (NPointFamily)
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- E′ → R′ (OS II). The original coordinate estimate yields a Wick partner
with a uniform growth bound. Every partner of these same Schwinger data has
the same n-point functionals, even without assuming the axioms on the rival. -/
theorem from_schwinger_to_wightman_uniqueness_and_growth
    {d : ℕ} [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz)
    (growth : OriginalGrowth E.S) :
    ∃ R : WightmanFamily d,
      IsWickPair E.S R.W ∧ WightmanAxiom.LinearGrowth R.W ∧
      ∀ V : NPointFamily d, IsWickPair E.S V → V = R.W := by
  obtain ⟨hn, s, a, γ, hs, ha, hbound⟩ := growth
  let estimate : OSReconstruction.OSIIOriginalLinearGrowthCondition d (toOS E) := by
    refine ⟨hn, s, hs, a, γ, ha, ?_⟩
    intro n hn' f
    rw [seminorm_eq]
    exact hbound n hn' f
  obtain ⟨W, pair, bound, unique⟩ :=
    OSReconstruction.e_to_r_osii_specification (toOS E) estimate
  refine ⟨ofWightman W, (pair_iff E.S W.W).mpr pair, ?_,
    fun V hV => unique V ((pair_iff E.S V).mp hV)⟩
  simpa only [OSReconstruction.OSIIWightmanGrowthCondition, WightmanAxiom.LinearGrowth,
    ofWightman_W, seminorm_eq] using bound

/-- E′ → R. The arity-linear Schwartz estimate yields a Wick partner. -/
theorem from_schwinger_to_wightman_existence
    {d : ℕ} [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz)
    (growth : ArityLinearGrowth E.S) :
    ∃ R : WightmanFamily d, IsWickPair E.S R.W := by
  obtain ⟨hn, s, a, b, γ, ha, hb, hbound⟩ := growth
  obtain ⟨W, pair⟩ := OSReconstruction.e_to_r_specification (toOS E)
    ⟨hn, s, a, b, γ, ha, hb, hbound⟩
  exact ⟨ofWightman W, (pair_iff E.S W.W).mpr pair⟩

/-- R → E. The specified continuation gives E0–E4 and the Wick pairing.
No cross-order estimate is assumed on R or asserted for E. -/
theorem from_wightman_to_schwinger_by_analytic_continuation
    {d : ℕ} [NeZero d] (R : WightmanFamily d) :
    ∃ E : OS d E2.InteriorPositiveTime E4.Schwartz,
      E.S = constructSchwinger R ∧ IsWickPair E.S R.W := by
  obtain ⟨A, hA, pair⟩ := OSReconstruction.r_to_e_specification (toWightman R)
  exact ⟨ofOS A, hA.trans (constructor_eq R).symm, (pair_iff A.S R.W).mpr pair⟩

end QFTInfra.WickRotationReconstruction
