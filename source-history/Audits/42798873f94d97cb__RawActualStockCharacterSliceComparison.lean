import CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.StockCharacterSliceRAW
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
open CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
open CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison

local notation "T" => (Fin 2→Circle)
local notation "D" => (CircleProductModel (Fin 2))
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance rawStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace (Fin 2)

def rawSwap : Fin 2≃Fin 2 := Equiv.swap 0 1
def rawVect (a b : ℂ) : Fin 2→ℂ := fun k↦if k=0 then a else b

/-- Both phase indices genuinely move, and the resulting book
area in the moved complex plane is literally one, not zero. -/
theorem raw_book_area_nonzero :
    (2*Real.pi)⁻¹ * actualStandardSlicePair
      (actualBookSliceReindex rawSwap (rawVect 1 0))
      (actualBookSliceReindex rawSwap (rawVect Complex.I 0))=1 := by
  rw [actualBookSliceReindex_symplectic]
  unfold actualStandardSlicePair
  rw [Fin.sum_univ_two]
  norm_num [rawVect,Complex.I_re,Complex.I_im]

def rawNormals (k : Fin 2) : ℝ→L[ℝ]ℝ :=
  if k=0 then ContinuousLinearMap.id ℝ ℝ else 0

/-- The rescale in the target is checked against a strictly
nonzero signed coefficient in a literal unit normal. -/
theorem raw_book_active_moment_minus_pi :
    actualBookNormalizedSliceMoment (rawNormals ∘ rawSwap)
      (actualBookSliceReindex rawSwap (rawVect 1 0)) (1:ℝ)=-Real.pi := by
  rw [actualBookSliceReindex_preserves_moment rawSwap rawNormals (rawNormals ∘ rawSwap) (fun _↦rfl)]
  unfold actualStandardSliceMoment
  rw [Fin.sum_univ_two]
  norm_num [rawNormals,rawVect,Complex.normSq_one,Complex.normSq_zero]

def rawTwoBlocks : (Unit⊕Unit)≃Fin 2 where
  toFun := Sum.elim (fun _↦0) (fun _↦1)
  invFun k := if k=0 then .inl () else .inr ()
  left_inv k := by
    rcases k with ⟨⟩|⟨⟩ <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

def rawMarkedBasis : Basis (Unit⊕Unit) ℤ (Fin 2→ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).reindex rawTwoBlocks.symm

def rawLeftFactor : (Unit→Circle)→*((Unit⊕Unit)→Circle) where
  toFun := stockLeftCirclePart
  map_one' := by
    funext k
    cases k <;> rfl
  map_mul' u v := by
    funext k
    cases k with
    | inl k => rfl
    | inr k => exact (one_mul (1:Circle)).symm

def rawH : Subgroup T :=
  ((actualStockBasisTorusIso rawMarkedBasis).toMonoidHom.comp rawLeftFactor).range

theorem rawH_exact_left_range : range
    (fun z : Unit→Circle↦actualStockBasisTorusIso rawMarkedBasis (stockLeftCirclePart z))=(rawH:Set T) := rfl

/-- A true closed left-factor subgroup in the two-factor stock
ambient model. Its embedded primitive curve is the actual
full-time stock line of its native first primitive column. -/
theorem raw_proper_stabilizer_ambient_line (t : ℝ) :
    (actualMarkedEmbeddedStabilizerIso (actualStockBasisTorusIso rawMarkedBasis) rawH
      rawH_exact_left_range (Pi.mulSingle () (Circle.exp (2*Real.pi*t)))).val=
      actualStockPeriodExp (K:=Fin 2)
        (t•stockIntegralPeriodCast (Pi.single (0:Fin 2) (1:ℤ))) := by
  rw [actualMarkedBookPrimitive_ambient_curve rawMarkedBasis rawH rawH_exact_left_range]
  have h : rawTwoBlocks (Sum.inl ())=0 := rfl
  obtain h := congrArg (Pi.basisFun ℤ (Fin 2)) h
  simpa only [rawMarkedBasis,Module.Basis.reindex_apply,Equiv.symm_symm,Pi.basisFun_apply] using
    congrArg (fun a : Fin 2→ℤ↦actualStockPeriodExp (K:=Fin 2) (t•stockIntegralPeriodCast a)) h

/-- For the same proper marked stabilizer, its primitive phase
is nonzero at half a positive period: it acts as -1. -/
theorem raw_proper_stabilizer_half_period :
    (actualMarkedBookCharacter rawMarkedBasis rawH rawH_exact_left_range ()
      (actualMarkedEmbeddedStabilizerIso (actualStockBasisTorusIso rawMarkedBasis) rawH rawH_exact_left_range
        (Pi.mulSingle () (Circle.exp (2*Real.pi*(1/2))))):ℂ)=-1 := by
  change (((actualMarkedEmbeddedStabilizerIso (actualStockBasisTorusIso rawMarkedBasis) rawH
    rawH_exact_left_range).symm ((actualMarkedEmbeddedStabilizerIso (actualStockBasisTorusIso rawMarkedBasis)
      rawH rawH_exact_left_range) (Pi.mulSingle () (Circle.exp (2*Real.pi*(1/2))))) ():Circle):ℂ)=-1
  rw [MulEquiv.symm_apply_apply,Pi.mulSingle_eq_same]
  have h : 2*Real.pi*(1/2)=Real.pi := by ring
  rw [h,Circle.coe_exp,Complex.exp_pi_mul_I]


/-- The raw calibration uses an actual closed proper subgroup,
not merely a relabeled copy of the whole ambient group. -/
theorem raw_stabilizer_isClosed_and_proper : IsClosed (rawH:Set T) ∧ rawH≠⊤ := by
  refine ⟨?_,?_⟩
  · rw [←rawH_exact_left_range]
    have h : Continuous (fun z : Unit→Circle↦stockLeftCirclePart (J:=Unit) z) := by
      apply continuous_pi
      intro k
      cases k with
      | inl k => exact continuous_apply k
      | inr _ => exact continuous_const
    exact (isCompact_range ((actualStockBasisTorusHomeomorph rawMarkedBasis).continuous.comp h)).isClosed
  · intro h
    let F := actualStockBasisTorusIso rawMarkedBasis
    let r : (Unit⊕Unit)→Circle := stockRightCirclePart (fun _ : Unit↦Circle.exp Real.pi)
    have hr : F r∈(rawH:Set T) := by rw [h]; exact Subgroup.mem_top _
    rw [←rawH_exact_left_range] at hr
    obtain ⟨z,hz⟩ := hr
    have he : stockLeftCirclePart z=r := F.injective hz
    have h1 : (1:Circle)=Circle.exp Real.pi := congrFun he (Sum.inr ())
    have hc : (1:ℂ)=-1 := by
      simpa only [Circle.coe_one,Circle.coe_exp,Complex.exp_pi_mul_I] using congrArg Subtype.val h1
    norm_num at hc

end CannasHarness.StockCharacterSliceRAW

#print axioms CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity.actual_complex_parameter_deriv_of_zero
#print axioms CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity.actual_complex_parameter_eq_of_initial_derivative
#print axioms CannasHarness.Chapter28ActualStockCircleCharacterNativeJet.actualStockCircleCharacterJet
#print axioms CannasHarness.Chapter28ActualStockCircleCharacterNativeJet.exists_actualStockPeriodLine_through
#print axioms CannasHarness.Chapter28ActualStockCircleCharacterNativeJet.actualStockCircleCharacter_eq_of_nativeJet
#print axioms CannasHarness.Chapter28ActualStockCircleCharacterNativeJet.actualStockCircleCharacters_reindex_of_basisJets
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceReindex
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceReindex_apply
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualStandardSlicePair
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceReindex_symplectic
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualStandardSliceMoment
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceReindex_moment
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceCharacterAction
#print axioms CannasHarness.Chapter28ActualMatchedComplexSliceReindex.actualComplexSliceReindex_intertwines_basisJets
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedStabilizerHom
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedStabilizerHom_bijective
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedStabilizerIso
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedStabilizerIso_val
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedCharacter_eq_of_primitivePhases
#print axioms CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison.actualMarkedEmbeddedCharacters_reindex_of_primitivePhases
#print axioms CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching.actualStockOneParameter_eq_of_ambient_nativeJet
#print axioms CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching.actualStockAmbientPrimitiveCurve_eq_stockPeriodLine
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.bookComplexScale
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.bookComplexScale_ne_zero
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookSliceReindex
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookSliceReindex_apply
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookSliceReindex_symplectic
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookNormalizedSliceMoment
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookSliceReindex_preserves_moment
#print axioms CannasHarness.Chapter28ActualBookSlicePositiveScale.actualBookSliceReindex_intertwines
#print axioms CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison.actualMarkedBookPrimitive_ambient_curve
#print axioms CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison.actualMarkedBookPrimitive_eq_of_nativeJet
#print axioms CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison.actualMarkedBookCharacter
#print axioms CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison.actualOriginalSliceCharacter_eq_markedBook
#print axioms CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison.actualMarkedBookSlice_matches_original_Phases
#print axioms CannasHarness.StockCharacterSliceRAW.raw_book_area_nonzero
#print axioms CannasHarness.StockCharacterSliceRAW.raw_book_active_moment_minus_pi
#print axioms CannasHarness.StockCharacterSliceRAW.raw_proper_stabilizer_ambient_line
#print axioms CannasHarness.StockCharacterSliceRAW.raw_proper_stabilizer_half_period

#print axioms CannasHarness.StockCharacterSliceRAW.raw_stabilizer_isClosed_and_proper
