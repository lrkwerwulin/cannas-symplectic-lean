import CannasHarness.Chapter24ActualSO3ShiftedProduct
import CannasHarness.Chapter24ActualSO3KksChartClosed

/-! §24.4, PDF p. 158:b002. Exact chart expression and vanishing
ordinary exterior for the same native signed SO(3) product form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

noncomputable section
open Set Function Filter Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3ShiftedProductClosed

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3SmoothKks
  Chapter24ActualSO3KksChartClosed Chapter24ActualSO3ShiftedProduct

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IM" => (ModelWithCorners.prod IW IO)

private theorem cotangent_inverse_derivative (z : W) :
    mfderiv IW IC cotPack z = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IC) (x := cotPack z)
  rw [ModelWithCorners.range_eq_univ IC,mfderivWithin_univ,
    preferredNativeCotangentChart_inverse,cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

private theorem cotangent_form_is_constant (q : NativeCotangent) :
    nativeCanonicalTwo q = nativeCanonicalTwo (cotPack 0) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin 2 → W := v
  have hw : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  have he := (nativeCanonicalTwo_eval q (w 0) (w 1)).trans
    (nativeCanonicalTwo_eval (cotPack 0) (w 0) (w 1)).symm
  change nativeCanonicalTwo q w = nativeCanonicalTwo (cotPack 0) w
  exact (congrArg (nativeCanonicalTwo q) hw.symm).trans
    (he.trans (congrArg (nativeCanonicalTwo (cotPack 0)) hw))

/-- Actual inverse of a product chart: the verified cotangent inverse
times the actual rotated-cap inverse, with the same intrinsic orbit. -/
def actualSignedChartInverse (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    ActualShiftTangent x → ActualShiftSpace x :=
  Prod.map cotPack (rotatedNativeOrbitChart A g).symm

def actualSignedChartDomain (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    Set (ActualShiftTangent x) :=
  univ ×ˢ (rotatedNativeOrbitChart A g).target

theorem actualSignedChartDomain_open (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    IsOpen (actualSignedChartDomain A g) :=
  isOpen_univ.prod (rotatedNativeOrbitChart A g).open_target

theorem actualSignedChartInverse_extChartAt
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    ((extChartAt IS q).symm : ActualShiftTangent x → ActualShiftSpace x) =
      actualSignedChartInverse A (actualOrbitRepresentative q.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  rw [extChartAt_prod,PartialEquiv.prod_symm]
  funext u
  apply Prod.ext
  · exact congrFun (preferredNativeCotangentChart_inverse q.1) u.1
  · change (extChartAt IO q.2).symm u.2 =
      (rotatedNativeOrbitChart A (actualOrbitRepresentative q.2)).symm u.2
    rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
    rfl

theorem actualSignedChartDomain_extChartAt
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    (extChartAt IS q).target = actualSignedChartDomain A (actualOrbitRepresentative q.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  have hc : (extChartAt IC q.1).target = univ := by
    apply eq_univ_of_forall
    intro z
    have hs : cotPack z ∈ (extChartAt IC q.1).source := by
      rw [extChartAt_source]
      simp [FiberBundle.chartedSpace_chartAt, mfld_simps, hom_trivializationAt_source,
        TangentBundle.trivializationAt_baseSet,Bundle.Trivial.fiberBundle_trivializationAt']
    have hh := (extChartAt IC q.1).map_source hs
    rwa [cotangent_extChart_coordinates,cotCoords_pack] at hh
  have ho : (extChartAt IO q.2).target =
      (rotatedNativeOrbitChart A (actualOrbitRepresentative q.2)).target := by
    rw [extChartAt_target,modelWithCornersSelf_coe_symm,Set.preimage_id_eq,
      ModelWithCorners.range_eq_univ,Set.inter_univ]
    rfl
  rw [extChartAt_prod]
  change (extChartAt IC q.1).target ×ˢ (extChartAt IO q.2).target = _
  rw [hc,ho]
  rfl

private theorem actualSignedChartInverse_derivative
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : ActualShiftTangent x) (hu : u ∈ actualSignedChartDomain A g) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv IM IS (actualSignedChartInverse A g) u =
      (ContinuousLinearMap.id ℝ W).prodMap
        (mfderiv IO IO (rotatedNativeOrbitChart A g).symm u.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let e := rotatedNativeOrbitChart A g
  have hm : e ∈ atlas (OrthogonalPlane x) (ActualAxialOrbit x) := ⟨g,rfl⟩
  have he := IsManifold.subset_maximalAtlas (I := IO) (n := ∞) hm
  have hEs : ContMDiffOn IO IO ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas he
  have hE := (hEs.contMDiffAt (e.open_target.mem_nhds hu.2)).mdifferentiableAt (by simp)
  have hC := (cotPack_smooth u.1).mdifferentiableAt (by simp)
  change mfderiv IM IS (Prod.map cotPack e.symm) u =
    (ContinuousLinearMap.id ℝ W).prodMap (mfderiv IO IO e.symm u.2)
  rw [mfderiv_prodMap hC hE,cotangent_inverse_derivative]

/-- The actual tensor of §24.4 pulled back by the actual product chart. -/
def actualSignedChartForm (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : ActualShiftTangent x) : ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ :=
  letI := actualCoadjointRotatedChartedSpace A
  (actualNativeShiftForm A (actualSignedChartInverse A g u)).compContinuousLinearMap
    (mfderiv IM IS (actualSignedChartInverse A g) u)

def actualSignedChartBlock (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : ActualShiftTangent x) : ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ :=
  (nativeCanonicalTwo (cotPack 0)).compContinuousLinearMap
    (ContinuousLinearMap.fst ℝ W (OrthogonalPlane x)) -
  (actualOrbitChartKksPullback A g u.2).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ W (OrthogonalPlane x))

/-- This is a chartwise equality only on the true chart domain, where the
actual inverse chart is differentiable. -/
theorem actualSignedChartForm_eq_block (A : NativeSO3CoadjointSpherePatch x hx)
    (g : G) : EqOn (actualSignedChartForm A g) (actualSignedChartBlock A g)
      (actualSignedChartDomain A g) := by
  intro u hu
  letI := actualCoadjointRotatedChartedSpace A
  unfold actualSignedChartForm actualSignedChartBlock
  rw [actualSignedChartInverse_derivative A g u hu]
  apply ContinuousAlternatingMap.ext
  intro v
  change
    (actualNativeShiftForm A (actualSignedChartInverse A g u))
      (fun i => ((ContinuousLinearMap.id ℝ W).prodMap
        (mfderiv IO IO (rotatedNativeOrbitChart A g).symm u.2)) (v i)) = _
  unfold actualNativeShiftForm
  rw [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.sub_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change nativeCanonicalTwo (cotPack u.1) (fun i => (v i).1) -
    actualNativeOrbitKks A ((rotatedNativeOrbitChart A g).symm u.2)
      (fun i => mfderiv IO IO (rotatedNativeOrbitChart A g).symm u.2 (v i).2) =
    nativeCanonicalTwo (cotPack 0) (fun i => (v i).1) -
    actualNativeOrbitKks A ((rotatedNativeOrbitChart A g).symm u.2)
      (fun i => mfderiv IO IO (rotatedNativeOrbitChart A g).symm u.2 (v i).2)
  rw [cotangent_form_is_constant (cotPack u.1)]
  rfl

private theorem alternating_pullback_bounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    IsBoundedLinearMap ℝ (fun η : F [⋀^Fin 2]→L[ℝ] ℝ => η.compContinuousLinearMap L) := by
  let K : (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L
  exact (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap
    (𝕜 := ℝ) (fun η : F [⋀^Fin 2]→L[ℝ] ℝ => η.compContinuousLinearMap L)).mp
    ⟨K.toLinearMap.isLinear,K.continuous⟩

theorem actualSignedChartForm_smooth (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    ContDiffOn ℝ ∞ (actualSignedChartForm A g) (actualSignedChartDomain A g) := by
  let L : ActualShiftTangent x →L[ℝ] OrthogonalPlane x :=
    ContinuousLinearMap.snd ℝ W (OrthogonalPlane x)
  have h₁ : ContDiffOn ℝ ∞
      (fun _ : ActualShiftTangent x =>
        (nativeCanonicalTwo (cotPack 0)).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ W (OrthogonalPlane x))) (actualSignedChartDomain A g) :=
    contDiffOn_const
  have hL : MapsTo L (actualSignedChartDomain A g) (rotatedNativeOrbitChart A g).target :=
    fun _ hu => hu.2
  let targetMap : (OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ) →
      (ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ) := fun η => η.compContinuousLinearMap L
  have hK : ContDiff ℝ ∞ targetMap :=
    IsBoundedLinearMap.contDiff (E := OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ)
      (F := ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ) (alternating_pullback_bounded L)
  have hC : ContDiffOn ℝ ∞ (actualOrbitChartKksPullback A g ∘ L) (actualSignedChartDomain A g) :=
    (actualOrbitChartKksPullback_smooth A g).comp L.contDiff.contDiffOn hL
  have h₂ : ContDiffOn ℝ ∞ (fun u : ActualShiftTangent x =>
      (actualOrbitChartKksPullback A g (L u)).compContinuousLinearMap L)
      (actualSignedChartDomain A g) := hK.comp_contDiffOn hC
  exact (h₁.sub h₂).congr (actualSignedChartForm_eq_block A g)

private theorem alternatize_linear_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (D : F →L[ℝ] (F [⋀^Fin 2]→L[ℝ] ℝ)) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((alternating_pullback_bounded L).toContinuousLinearMap.comp (D.comp L)) =
      (ContinuousAlternatingMap.alternatizeUncurryFin D).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem altConstSubPull_exterior_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : E [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : F → F [⋀^Fin 2]→L[ℝ] ℝ) (D : F →L[ℝ] F [⋀^Fin 2]→L[ℝ] ℝ) (p : E)
    (hΩ : HasFDerivAt Ω D (L p))
    (hzero : ContinuousAlternatingMap.alternatizeUncurryFin D = 0) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun u => c - (Ω (L u)).compContinuousLinearMap L) p) = 0 := by
  let K := (alternating_pullback_bounded L).toContinuousLinearMap
  have hLP : HasFDerivAt (L : E → F) L p := L.hasFDerivAt
  have hD : HasFDerivAt (Ω ∘ L) (D.comp L) p :=
    HasFDerivAt.comp (F := F) (G := F [⋀^Fin 2]→L[ℝ] ℝ) p hΩ hLP
  have hK : HasFDerivAt (fun η : F [⋀^Fin 2]→L[ℝ] ℝ => η.compContinuousLinearMap L)
      K (Ω (L p)) := (alternating_pullback_bounded L).hasFDerivAt
  have hR : HasFDerivAt (fun u => (Ω (L u)).compContinuousLinearMap L)
      (K.comp (D.comp L)) p :=
    HasFDerivAt.comp (F := F [⋀^Fin 2]→L[ℝ] ℝ) (G := E [⋀^Fin 2]→L[ℝ] ℝ)
      (f := Ω ∘ L) (f' := D.comp L)
      (g := fun η : F [⋀^Fin 2]→L[ℝ] ℝ => η.compContinuousLinearMap L) (g' := K) p hK hD
  have hDer : HasFDerivAt (fun u => c - (Ω (L u)).compContinuousLinearMap L)
      ((0 : E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) - K.comp (D.comp L)) p :=
    (hasFDerivAt_const c p).sub hR
  rw [hDer.fderiv]
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
    (0 - K.comp (D.comp L)) = 0
  rw [map_sub,map_zero,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  change 0 - ContinuousAlternatingMap.alternatizeUncurryFin
    ((alternating_pullback_bounded L).toContinuousLinearMap.comp (D.comp L)) = 0
  rw [alternatize_linear_pullback L D,hzero]
  simp
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actualSignedChartBlock_exterior_zero (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : ActualShiftTangent x) (hu : u ∈ actualSignedChartDomain A g) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (actualSignedChartBlock A g) u) = 0 := by
  let L : ActualShiftTangent x →L[ℝ] OrthogonalPlane x :=
    ContinuousLinearMap.snd ℝ W (OrthogonalPlane x)
  let D := fderiv ℝ (actualOrbitChartKksPullback A g) u.2
  let c : ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ :=
    (nativeCanonicalTwo (cotPack 0)).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ W (OrthogonalPlane x))
  have hΩ : HasFDerivAt (actualOrbitChartKksPullback A g) D u.2 :=
    (((actualOrbitChartKksPullback_smooth A g).contDiffAt
      ((rotatedNativeOrbitChart A g).open_target.mem_nhds hu.2)).differentiableAt
      (by simp)).hasFDerivAt
  have h0 : ContinuousAlternatingMap.alternatizeUncurryFin D = 0 :=
    actualOrbitKks_chart_exterior_derivative_zero A g u.2
  exact altConstSubPull_exterior_zero L c (actualOrbitChartKksPullback A g) D u hΩ h0

/-- Exact stock unfolded exterior derivative of the new actual signed chart
form is zero; the only varying block is the actual two-plane KKS form. -/
theorem actualSignedChartForm_exterior_zero (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : ActualShiftTangent x) (hu : u ∈ actualSignedChartDomain A g) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (actualSignedChartForm A g) u) = 0 := by
  have hEq : actualSignedChartForm A g =ᶠ[𝓝 u] actualSignedChartBlock A g := by
    filter_upwards [(actualSignedChartDomain_open A g).mem_nhds hu] with z hz
    exact actualSignedChartForm_eq_block A g hz
  rw [hEq.fderiv_eq]
  exact actualSignedChartBlock_exterior_zero A g u hu

theorem actualSignedChartForm_exteriorWithin_zero
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (u : ActualShiftTangent x)
    (hu : u ∈ actualSignedChartDomain A g) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (actualSignedChartForm A g) (actualSignedChartDomain A g) u) = 0 := by
  rw [fderivWithin_of_isOpen (actualSignedChartDomain_open A g) hu]
  exact actualSignedChartForm_exterior_zero A g u hu

/-- Closedness on every actual extended chart of the true signed native
product, using the literal base-chart inverse and within-domain derivative. -/
theorem actualNativeSignedProduct_extChart_exterior_zero
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    ∀ u ∈ (extChartAt IS q).target,
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ
          (fun w : ActualShiftTangent x =>
            (actualNativeShiftForm A ((extChartAt IS q).symm w)).compContinuousLinearMap
              (mfderiv IM IS (extChartAt IS q).symm w))
          (extChartAt IS q).target u) = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  let g := actualOrbitRepresentative q.2
  have hI := actualSignedChartInverse_extChartAt A q
  have hd := actualSignedChartDomain_extChartAt A q
  intro u hu
  have hu' : u ∈ actualSignedChartDomain A g := hd ▸ hu
  rw [hd,hI]
  exact actualSignedChartForm_exteriorWithin_zero A g u hu'

#print axioms actualSignedChartInverse_extChartAt
#print axioms actualSignedChartDomain_extChartAt
#print axioms actualSignedChartForm_eq_block
#print axioms actualSignedChartForm_smooth
#print axioms actualSignedChartForm_exterior_zero
#print axioms actualSignedChartForm_exteriorWithin_zero
#print axioms actualNativeSignedProduct_extChart_exterior_zero

end CannasHarness.Chapter24ActualSO3ShiftedProductClosed
