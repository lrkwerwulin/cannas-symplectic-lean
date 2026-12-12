import CannasHarness.Chapter28OriginalMomentFullBands

/-! Native topology hypotheses of the ACTUAL two-coordinate interval
reduction surface, proved for its unchanged quotient topology. These
supply genuine model inputs for original-surface comparison, not a
postulated compact connected Hausdorff target. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIntervalModelTopology
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveTopology
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalMomentFibers

theorem actualIntervalModel_compact {a b : ℝ} (hab : a < b) : CompactSpace (OrbitQuotient a b) := by
  letI : CompactSpace (Level a b) := isCompact_iff_compactSpace.mp (intervalZeroLevel_isCompact hab)
  exact Quotient.compactSpace

/-- The original diagonal action is proper on the compact native level;
its actual orbit relation is exactly the existing circleSetoid. -/
theorem actualIntervalModel_t2 {a b : ℝ} (hab : a < b) : T2Space (OrbitQuotient a b) := by
  letI : CompactSpace (Level a b) := isCompact_iff_compactSpace.mp (intervalZeroLevel_isCompact hab)
  letI : MulAction Circle (Level a b) := {
    smul u z := ⟨(u : ℂ) • z.val,circle_smul_mem z.property u⟩
    one_smul z := by
      apply Subtype.ext
      change ((1 : Circle) : ℂ) • z.val = z.val
      rw [Circle.coe_one,one_smul]
    mul_smul u v z := by
      apply Subtype.ext
      change (((u*v : Circle) : ℂ) • z.val) = (u : ℂ) • ((v : ℂ) • z.val)
      rw [Circle.coe_mul,mul_smul] }
  letI : ContinuousSMul Circle (Level a b) := ⟨by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)⟩
  letI : ProperSMul Circle (Level a b) :=
    ⟨(continuous_smul.prodMk continuous_snd).isProperMap⟩
  have hSetoid : circleSetoid a b = MulAction.orbitRel Circle (Level a b) := by
    apply Setoid.ext
    intro z w
    change (∃ u : Circle, (u : ℂ) • z.val = w.val) ↔ ∃ u : Circle, u • w = z
    constructor
    · rintro ⟨u,hu⟩
      have he : u • z = w := Subtype.ext hu
      exact ⟨u⁻¹,by rw [← he,inv_smul_smul]⟩
    · rintro ⟨u,hu⟩
      refine ⟨u⁻¹,?_⟩
      have he : u⁻¹ • z = w := by rw [← hu,inv_smul_smul]
      exact congrArg Subtype.val he
  change T2Space (Quotient (circleSetoid a b))
  rw [hSetoid]
  infer_instance

/-- Both actual affine chart inverses are continuous on the entire
ordinary plane. Their overlapping connected ranges cover the actual
quotient, hence it is genuinely connected. -/
theorem actualIntervalModel_connected {a b : ℝ} (hab : a < b) : ConnectedSpace (OrbitQuotient a b) := by
  let s₀ := (orbitChart hab 0).symm
  let s₁ := (orbitChart hab 1).symm
  have hs₀ : Continuous s₀ := (continuousOn_univ.mp (by simpa using (orbitChart hab 0).continuousOn_symm))
  have hs₁ : Continuous s₁ := (continuousOn_univ.mp (by simpa using (orbitChart hab 1).continuousOn_symm))
  have hp : s₀ 1 = s₁ 1 := by
    apply (orbitToProjective_bijective hab).injective
    rw [orbitChart_inverse_projective,orbitChart_inverse_projective]
    unfold affinePoint
    congr 1
  have hInter : (Set.range s₀ ∩ Set.range s₁).Nonempty := ⟨s₀ 1,⟨1,rfl⟩,⟨1,hp.symm⟩⟩
  have hCover : Set.range s₀ ∪ Set.range s₁ = univ := by
    apply eq_univ_of_forall
    intro q
    rcases chartDomain_cover (orbitToProjective hab q) with hq|hq
    · exact Or.inl ⟨orbitChart hab 0 q,(orbitChart hab 0).left_inv hq⟩
    · exact Or.inr ⟨orbitChart hab 1 q,(orbitChart hab 1).left_inv hq⟩
  apply connectedSpace_iff_univ.mpr
  rw [← hCover]
  exact (isConnected_range hs₀).union hInter (isConnected_range hs₁)

end CannasHarness.Chapter28ActualIntervalModelTopology
