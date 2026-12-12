import CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace RawActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
local instance rawStockUnitChart : ChartedSpace (CircleProductModel Unit) (Unit→Circle) :=
  standardCircleProductChartedSpace Unit

theorem raw_book_period_angular_direction :
    ∃ u : EuclideanSpace ℝ (Fin 1),
      bookStockCircleAmbientJet (1:Circle) u=(2*Real.pi:ℂ)*Complex.I := by
  letI := finrank_real_complex_fact'
  have h : (2*Real.pi:ℂ)*Complex.I∈(ℝ∙((1:Circle):ℂ))ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [Complex.inner, Circle.coe_one,map_one,mul_one]
    simp [Complex.mul_re]
  rw [←range_mfderiv_coe_sphere (n:=1) (1:Circle)] at h
  exact h

/-- Check exactly +1 with actual nonzero native angular tangent,
positive-radius stock complex chart and unit momentum tangent. -/
theorem raw_book_period_one_positive_sign :
    ∃ u : EuclideanSpace ℝ (Fin 1),
      (2*Real.pi)⁻¹ * complexCoordinateArea
        (mfderiv ((𝓡 1).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) (actualBookStockPolarInverse 5)
          ((1:Circle),(3:ℝ)) (u,0))
        (mfderiv ((𝓡 1).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) (actualBookStockPolarInverse 5)
          ((1:Circle),(3:ℝ)) (0,1)) = (1:ℝ) := by
  obtain ⟨u,hu⟩ := raw_book_period_angular_direction
  refine ⟨u,?_⟩
  rw [actualBookStockPolarInverse_signed_pullback 5 ((1:Circle),(3:ℝ)) (by norm_num)]
  change bookStockCircleAngleJet 1 u * 1 - 0 * bookStockCircleAngleJet 1 0 = 1
  rw [mul_one,zero_mul,sub_zero,bookStockCircleAngleJet,hu,Circle.coe_one]
  have h : complexCoordinateArea 1 ((2*Real.pi:ℂ)*Complex.I)=2*Real.pi := by
    simp [complexCoordinateArea,Complex.mul_im]
  rw [h,inv_mul_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)]

theorem raw_mixed_zero_and_negative_free_momentum :
    let b : Unit→ℝ := fun _↦1
    let x : StockMixedCell Unit Unit := (1,(fun _↦ -1),fun _↦0)
    let p : bookMixedPolarFreeDomain (I:=Unit) b := ⟨x,by intro j; change (-1:ℝ)<1; norm_num⟩
    let z := bookMixedPolarDiffeomorph (I:=Unit) b p
    z.val (Sum.inl ())=(0:ℂ) ∧ bookPolarFreeMomentum 1 (z.val (Sum.inr ()))=(-1:ℝ) ∧
      (bookMixedPolarDiffeomorph (I:=Unit) b).symm z=p := by
  dsimp only
  refine ⟨rfl,?_,(bookMixedPolarDiffeomorph (I:=Unit) (fun _ : Unit↦1)).symm_apply_apply _⟩
  change 1-Complex.normSq (((1:Circle):ℂ)*(Real.sqrt (2*(1-(-1:ℝ))):ℂ))/2=(-1:ℝ)
  rw [Circle.coe_one,one_mul,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt]
  all_goals norm_num
end RawActualBookFiniteMixedPolar

#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarComplexDomain
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarFreeDomain
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarComplexCoordinate
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarFreeCoordinate
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.actualBookMixedPolarWrite
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarWrite
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarRead
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarRead_write
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarWrite_read
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.actualBookMixedPolarWrite_equivariant
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarRead_smooth
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarWrite_smooth
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolar.bookMixedPolarDiffeomorph
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarPair
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarPairJet
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarPairJet_momentum
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarWrite_jet_collapsed
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarWrite_jet_free
#print axioms CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor.bookMixedPolarWrite_full_signed_tensor
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.bookStockCircleAmbientJet
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.bookStockCircleAngleJet
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.bookStockCircleAmbientJet_orthogonal
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.bookStockCircleAmbientJet_rotate
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.bookPolarFreeRadius_hasDerivAt
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.actualBookStockPolarInverse
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.actualBookStockPolarInverse_mfderiv
#print axioms CannasHarness.Chapter28ActualBookStockPolarSignedJet.actualBookStockPolarInverse_signed_pullback
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarNonzeroComplex
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarStrictFreeDomain
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeMomentum
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeRadius
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeAngle
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeRead
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeWrite
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeRadius_read
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeWrite_norm
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeWrite_read
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeRead_write
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeRead_smooth
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarFreeWrite_smooth
#print axioms CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph.bookPolarScalarDiffeomorph
#print axioms RawActualBookFiniteMixedPolar.raw_book_period_angular_direction
#print axioms RawActualBookFiniteMixedPolar.raw_book_period_one_positive_sign
#print axioms RawActualBookFiniteMixedPolar.raw_mixed_zero_and_negative_free_momentum
