import CannasHarness.Chapter24ActualSO3CoadjointNormalPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Cannas §24.4 b002: an actual local positive-cap chart through a
nonzero SO(3) coadjoint value, using the literal Gram chart and
the original native orbit derivative. Not a global KKS assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3AxialRiesz
  Chapter22ActualSO3CoadjointAngular Chapter24ActualSO3CoadjointNormalPlane

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

abbrev OrthogonalPlane (x : Position) := (innerSL ℝ x).ker

def radialCoefficient (x y : Position) : ℝ := inner ℝ x y / inner ℝ x x

private def radialCoefficientL (x : Position) : Position →L[ℝ] ℝ :=
  (inner ℝ x x)⁻¹ • innerSL ℝ x

private theorem radialCoefficientL_apply (x y : Position) :
    radialCoefficientL x y = radialCoefficient x y := by
  change (inner ℝ x x)⁻¹ * inner ℝ x y = _
  rw [radialCoefficient,div_eq_mul_inv,mul_comm]

private def axialNormalSubtraction (x : Position) : Position →L[ℝ] Position :=
  ContinuousLinearMap.id ℝ _ - ((ContinuousLinearMap.id ℝ ℝ).smulRight x).comp
    (radialCoefficientL x)

private theorem axialNormalSubtraction_apply (x y : Position) :
    axialNormalSubtraction x y = y - radialCoefficient x y • x := by
  change y - radialCoefficientL x y • x = _
  rw [radialCoefficientL_apply]

/-- Canonical orthogonal projection to the actual native derivative plane,
with the given axial normalization rather than a chosen chart scale. -/
def axialPlaneProjection (x : Position) (hx : x ≠ 0) : Position →L[ℝ] OrthogonalPlane x :=
  (axialNormalSubtraction x).codRestrict (OrthogonalPlane x) (by
    intro y
    change inner ℝ x (axialNormalSubtraction x y) = 0
    rw [axialNormalSubtraction_apply,inner_sub_right,real_inner_smul_right,radialCoefficient,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx),sub_self])

theorem axialPlaneProjection_decompose (x : Position) (hx : x ≠ 0) (y : Position) :
    y = (axialPlaneProjection x hx y).val + radialCoefficient x y • x := by
  change y = axialNormalSubtraction x y + radialCoefficient x y • x
  rw [axialNormalSubtraction_apply,sub_add_cancel]

private theorem axialPlaneProjection_center (x : Position) (hx : x ≠ 0) :
    axialPlaneProjection x hx x = 0 := by
  apply Subtype.ext
  change axialNormalSubtraction x x = 0
  rw [axialNormalSubtraction_apply,radialCoefficient,div_self (inner_self_ne_zero.mpr hx),
    one_smul,sub_self]

private theorem axialPlaneProjection_fixed (x : Position) (hx : x ≠ 0) (u : OrthogonalPlane x) :
    axialPlaneProjection x hx u.val = u := by
  apply Subtype.ext
  change axialNormalSubtraction x u.val = u.val
  have h : inner ℝ x u.val = 0 := u.property
  rw [axialNormalSubtraction_apply,radialCoefficient,h,zero_div,zero_smul,sub_zero]

private theorem radialCoefficient_pos (x : Position) (hx : x ≠ 0) {y : Position}
    (h : 0 < inner ℝ x y) : 0 < radialCoefficient x y :=
  div_pos h (real_inner_self_pos.mpr hx)

private theorem axial_norm_decompose (x : Position) (hx : x ≠ 0) (y : Position) :
    inner ℝ y y = inner ℝ (axialPlaneProjection x hx y).val (axialPlaneProjection x hx y).val +
      radialCoefficient x y ^ 2 * inner ℝ x x := by
  let u := axialPlaneProjection x hx y
  let t := radialCoefficient x y
  have hup : inner ℝ x u.val = 0 := u.property
  have hup' : inner ℝ u.val x = 0 := (real_inner_comm _ _).trans hup
  calc
    inner ℝ y y = inner ℝ (u.val + t • x) (u.val + t • x) :=
      congrArg (fun w : Position => inner ℝ w w) (axialPlaneProjection_decompose x hx y)
    _ = _ := by
      rw [real_inner_add_add_self,real_inner_smul_right,real_inner_smul_left,
        real_inner_smul_right,hup',mul_zero,mul_zero,add_zero]
      change inner ℝ u.val u.val + t * (t * inner ℝ x x) =
        inner ℝ u.val u.val + t^2 * inner ℝ x x
      ring

/-- Positive round-sphere points are uniquely determined by the native
orthogonal plane coordinates. This is literal real radial algebra. -/
theorem axialPositiveSphere_project_injective (x : Position) (hx : x ≠ 0)
    {y z : Position} (hy : 0 < inner ℝ x y) (hz : 0 < inner ℝ x z)
    (hn : inner ℝ y y = inner ℝ z z)
    (hp : axialPlaneProjection x hx y = axialPlaneProjection x hx z) :
    y = z := by
  rw [axial_norm_decompose x hx y,axial_norm_decompose x hx z,hp] at hn
  have he := add_left_cancel hn
  have he2 : radialCoefficient x y ^ 2 = radialCoefficient x z ^ 2 :=
    (mul_right_cancel₀ (inner_self_ne_zero.mpr hx)) he
  have hpos1 := radialCoefficient_pos x hx hy
  have hpos2 := radialCoefficient_pos x hx hz
  have ht : radialCoefficient x y = radialCoefficient x z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he2 with q | q
    · exact q
    · linarith
  calc
    y = (axialPlaneProjection x hx y).val + radialCoefficient x y • x :=
      axialPlaneProjection_decompose x hx y
    _ = (axialPlaneProjection x hx z).val + radialCoefficient x z • x := by rw [hp,ht]
    _ = z := (axialPlaneProjection_decompose x hx z).symm

private theorem trueOrbit_rotation (x : Position) (g : G) :
    actualAxialCoadjointOrbit x g = rotationCLM g x := by
  unfold actualAxialCoadjointOrbit
  rw [actualCoadjoint_is_original_rotation,actualDualAxialIdentification.symm_apply_apply]

private theorem trueOrbit_norm_sq (x : Position) (g : G) :
    inner ℝ (actualAxialCoadjointOrbit x g) (actualAxialCoadjointOrbit x g) = inner ℝ x x := by
  rw [trueOrbit_rotation]
  have ho : g.valᵀ * g.val = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.property).1
  have hd : (g.val *ᵥ x.ofLp) ⬝ᵥ (g.val *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,ho,vecMul_one]
  simpa only [PiLp.inner_apply,dotProduct,RCLike.inner_apply',RCLike.conj_to_real,
    rotation_coordinates,WithLp.ofLp_toLp] using hd

def actualGramOrbitVector (x : Position) (A : Skew) : Position :=
  actualAxialCoadjointOrbit x (actualSO3IdentityGramChart.symm A)

private theorem actualGramOrbitVector_linear_readout (x : Position) :
    actualGramOrbitVector x = ((ContinuousLinearMap.apply ℝ Position x).comp ambientMatrixOperator) ∘
      (fun A : Skew => (actualSO3IdentityGramChart.symm A).val) := by
  funext A
  unfold actualGramOrbitVector
  rw [trueOrbit_rotation]
  rfl

private theorem actualGramOrbitVector_smooth (x : Position) :
    ContDiffOn ℝ ∞ (actualGramOrbitVector x) actualSO3IdentityGramChart.target := by
  rw [actualGramOrbitVector_linear_readout]
  exact ((ContinuousLinearMap.apply ℝ Position x).comp ambientMatrixOperator).contDiff.comp_contDiffOn
    actualSO3IdentityGramChart_inverse_smooth

private theorem actualGramOrbitVector_center (x : Position) : actualGramOrbitVector x 0 = x := by
  unfold actualGramOrbitVector actualAxialCoadjointOrbit
  rw [actualSO3IdentityGramChart_inverse_at_zero.2,actualSO3Coadjoint_one,
    actualDualAxialIdentification.symm_apply_apply]

private theorem actualGramOrbitVector_hasFDerivAt (x : Position) :
    HasFDerivAt (actualGramOrbitVector x) (gramSkewAt x) 0 := by
  rw [actualGramOrbitVector_linear_readout]
  exact ((ContinuousLinearMap.apply ℝ Position x).comp ambientMatrixOperator).hasFDerivAt.comp
    (0 : Skew) actualSO3IdentityGramChart_inverse_hasFDerivAt_zero

theorem gramSkewAt_eq_actual_native_orbit_derivative (x : Position) :
    gramSkewAt x = mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
  exact (gramSkewAt_bookAxial a x).trans (actualAxialCoadjointOrbit_mfderiv_one x a).symm

private def actualHorizontalDerivative (x : Position) (hx : x ≠ 0) :
    Skew →L[ℝ] OrthogonalPlane x :=
  (gramSkewAt x).codRestrict (OrthogonalPlane x) (by
    intro A
    have h : gramSkewAt x A ∈ Set.range (fun B : Skew => (show Position from
      mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) B)) :=
      ⟨A,(DFunLike.congr_fun (gramSkewAt_eq_actual_native_orbit_derivative x) A).symm⟩
    rwa [actualAxialCoadjointOrbit_range_one x hx] at h)

private theorem actualHorizontalDerivative_surjective (x : Position) (hx : x ≠ 0) :
    Surjective (actualHorizontalDerivative x hx) := by
  intro u
  have h : u.val ∈ {y : Position | inner ℝ x y = 0} := u.property
  rw [← actualAxialCoadjointOrbit_range_one x hx] at h
  obtain ⟨A,hA⟩ := h
  exact ⟨A,Subtype.ext ((DFunLike.congr_fun (gramSkewAt_eq_actual_native_orbit_derivative x) A).trans hA)⟩

/-- There is a genuine finite-dimensional normalizing choice of Gram
parameters with native tangent inclusion before the IFT. -/
theorem actualGramOrbit_geometric_parameter_jet (x : Position) (hx : x ≠ 0) :
    ∃ L : OrthogonalPlane x →L[ℝ] Skew,
      HasFDerivAt (actualGramOrbitVector x ∘ L) (OrthogonalPlane x).subtypeL 0 ∧
      HasFDerivAt (axialPlaneProjection x hx ∘ actualGramOrbitVector x ∘ L)
        (ContinuousLinearMap.id ℝ (OrthogonalPlane x)) 0 := by
  let B := actualHorizontalDerivative x hx
  obtain ⟨L,hBL⟩ := B.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (actualHorizontalDerivative_surjective x hx))
  have hLift : (gramSkewAt x).comp L = (OrthogonalPlane x).subtypeL := by
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg Subtype.val (DFunLike.congr_fun hBL u)
  have hHd : HasFDerivAt (actualGramOrbitVector x) (gramSkewAt x) (L 0) := by
    simpa only [map_zero] using actualGramOrbitVector_hasFDerivAt x
  have hg := hHd.comp (0 : OrthogonalPlane x) (L.hasFDerivAt (x := 0))
  rw [hLift] at hg
  have hP : (axialPlaneProjection x hx).comp (OrthogonalPlane x).subtypeL =
      ContinuousLinearMap.id ℝ (OrthogonalPlane x) := by
    apply ContinuousLinearMap.ext
    intro u
    exact axialPlaneProjection_fixed x hx u
  refine ⟨L,hg,?_⟩
  have hp := (axialPlaneProjection x hx).hasFDerivAt.comp (0 : OrthogonalPlane x) hg
  rwa [hP] at hp

/-- The ambient open set picked out by the actual positive hemisphere
and an open set of the native horizontal coordinates. -/
def axialSphereWindow (x : Position) (hx : x ≠ 0) (J : Set (OrthogonalPlane x)) : Set Position :=
  {y | 0 < inner ℝ x y ∧ axialPlaneProjection x hx y ∈ J}

theorem axialSphereWindow_open (x : Position) (hx : x ≠ 0) {J : Set (OrthogonalPlane x)}
    (hJ : IsOpen J) :
    IsOpen (axialSphereWindow x hx J) :=
  (isOpen_lt continuous_const (innerSL ℝ x).continuous).inter
    (hJ.preimage (axialPlaneProjection x hx).continuous)

/-- A chart described in the actual ambient tangent model, not
a coordinate map into an independent plane or a claimed global atlas. -/
structure NativeSO3CoadjointSpherePatch (x : Position) (hx : x ≠ 0) where
  coordinates : Set (OrthogonalPlane x)
  parameter : OrthogonalPlane x → Position
  representatives : OrthogonalPlane x → G
  coordinates_open : IsOpen coordinates
  center_coordinates : (0 : OrthogonalPlane x) ∈ coordinates
  parameter_smooth : ContDiffOn ℝ ∞ parameter coordinates
  parameter_center : parameter 0 = x
  parameter_tangent : HasFDerivAt parameter (OrthogonalPlane x).subtypeL 0
  representatives_in_gram : ContDiffOn ℝ ∞ (fun u => (representatives u).val) coordinates
  representative_center : representatives 0 = 1
  native_placement : ∀ u ∈ coordinates, parameter u = actualAxialCoadjointOrbit x (representatives u)
  onto_coordinates : ∀ u ∈ coordinates, axialPlaneProjection x hx (parameter u) = u
  true_orbit_intersection :
    Set.range (actualAxialCoadjointOrbit x) ∩ axialSphereWindow x hx coordinates =
      parameter '' coordinates
  positive_sphere_intersection :
    {y : Position | inner ℝ y y = inner ℝ x x} ∩ axialSphereWindow x hx coordinates =
      parameter '' coordinates

/-- The genuinely available native SO(3) orbit occupies the positive
sphere cap near every nonzero value. The projection is inverted by
actual orbit representatives and has the exact native tangent inclusion. -/
theorem actual_so3_coadjoint_exists_local_sphere_patch (x : Position) (hx : x ≠ 0) :
    Nonempty (NativeSO3CoadjointSpherePatch x hx) := by
  obtain ⟨L,hHder,hgder⟩ := actualGramOrbit_geometric_parameter_jet x hx
  let E := OrthogonalPlane x
  let P := axialPlaneProjection x hx
  let H : E → Position := actualGramOrbitVector x ∘ L
  let g : E → E := P ∘ H
  let S : Set E := L ⁻¹' actualSO3IdentityGramChart.target
  have hS : IsOpen S := actualSO3IdentityGramChart.open_target.preimage L.continuous
  have h0S : (0 : E) ∈ S := by
    change L 0 ∈ actualSO3IdentityGramChart.target
    rw [map_zero]
    exact actualSO3IdentityGramChart_inverse_at_zero.1
  have hH0 : H 0 = x := by
    change actualGramOrbitVector x (L 0) = x
    rw [map_zero,actualGramOrbitVector_center]
  have hg0 : g 0 = 0 := by
    change P (H 0) = 0
    rw [hH0]
    exact axialPlaneProjection_center x hx
  have hHs : ContDiffOn ℝ ∞ H S :=
    (actualGramOrbitVector_smooth x).comp L.contDiff.contDiffOn (fun _ h => h)
  have hgs : ContDiffOn ℝ ∞ g S := P.contDiff.comp_contDiffOn hHs
  have hgat : ContDiffAt ℝ ∞ g 0 := (hgs _ h0S).contDiffAt (hS.mem_nhds h0S)
  have hgid : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 := hgder
  let N := hgat.toOpenPartialHomeomorph g hgid (by simp)
  have hN : (N : E → E) = g := rfl
  have h0N : (0 : E) ∈ N.source := hgat.mem_toOpenPartialHomeomorph_source hgid (by simp)
  have hN0 : N (0 : E) = 0 := hg0
  have hInv0 : N.symm (0 : E) = 0 :=
    (congrArg (N.symm : E → E) hN0.symm).trans (N.left_inv h0N)
  let Iso : Set (E →L[ℝ] E) := Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hIso : IsOpen Iso := ContinuousLinearEquiv.isOpen
  have hIdIso : fderiv ℝ g (0 : E) ∈ Iso :=
    ⟨ContinuousLinearEquiv.refl ℝ E,hgid.fderiv.symm⟩
  have hDiff : (fderiv ℝ g) ⁻¹' Iso ∈ 𝓝 (0 : E) :=
    (hgat.continuousAt_fderiv (by simp)).preimage_mem_nhds (hIso.mem_nhds hIdIso)
  obtain ⟨V,hVsub,hVo,h0V⟩ := mem_nhds_iff.mp hDiff
  have hPosAt : ContinuousAt (fun u : E => inner ℝ x (H u)) 0 :=
    (innerSL ℝ x).continuous.continuousAt.comp
      ((hHs _ h0S).continuousWithinAt.continuousAt (hS.mem_nhds h0S))
  have h0Pos : 0 < inner ℝ x (H (0 : E)) := by
    rw [hH0]
    exact real_inner_self_pos.mpr hx
  have hPosNh : {u : E | 0 < inner ℝ x (H u)} ∈ 𝓝 (0 : E) :=
    hPosAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h0Pos)
  obtain ⟨W,hWsub,hWo,h0W⟩ := mem_nhds_iff.mp hPosNh
  let I := (N.source ∩ S) ∩ (V ∩ W)
  let J := N '' I
  have hIo : IsOpen I := (N.open_source.inter hS).inter (hVo.inter hWo)
  have h0I : (0 : E) ∈ I := ⟨⟨h0N,h0S⟩,⟨h0V,h0W⟩⟩
  have hIN : I ⊆ N.source := fun _ h => h.1.1
  have hJ : IsOpen J := N.isOpen_image_of_subset_source hIo hIN
  have h0J : (0 : E) ∈ J := ⟨0,h0I,hN0⟩
  have hJN : J ⊆ N.target := by
    rintro _ ⟨b,hb,rfl⟩
    exact N.map_source (hIN hb)
  have hJI : MapsTo N.symm J I := by
    rintro _ ⟨b,hb,rfl⟩
    rwa [N.left_inv (hIN hb)]
  have hInv_smooth : ContDiffOn ℝ ∞ (N.symm : E → E) J := by
    intro b hb
    have hI := hJI hb
    have hc : ContDiffAt ℝ ∞ g (N.symm b) :=
      (hgs _ hI.1.2).contDiffAt (hS.mem_nhds hI.1.2)
    obtain ⟨e,he⟩ := hVsub hI.2.1
    have hd : HasFDerivAt g (e : E →L[ℝ] E) (N.symm b) := by
      rw [he]
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    exact (N.contDiffAt_symm (f₀' := e) (hJN hb) (by rwa [hN]) (by rwa [hN]) :
      ContDiffAt ℝ ∞ (N.symm : E → E) b).contDiffWithinAt
  have hInv_der : HasFDerivAt (N.symm : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
    have t : (0 : E) ∈ N.target := hJN h0J
    have hd : HasFDerivAt N ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) (N.symm 0) := by
      rw [hN,hInv0]
      exact hgid
    exact N.hasFDerivAt_symm t hd
  let F : E → Position := H ∘ N.symm
  let R : E → G := fun u => actualSO3IdentityGramChart.symm (L (N.symm u))
  have hF0 : F 0 = x := by
    change H (N.symm 0) = x
    rw [hInv0,hH0]
  have hR0 : R 0 = 1 := by
    dsimp [R]
    rw [hInv0,map_zero,actualSO3IdentityGramChart_inverse_at_zero.2]
  have hLs : ContDiffOn ℝ ∞ (L ∘ N.symm) J := L.contDiff.comp_contDiffOn hInv_smooth
  have hRs : ContDiffOn ℝ ∞ (fun u => (R u).val) J :=
    actualSO3IdentityGramChart_inverse_smooth.comp hLs (fun b hb => (hJI hb).1.2)
  have hFs : ContDiffOn ℝ ∞ F J :=
    hHs.comp hInv_smooth (fun b hb => (hJI hb).1.2)
  have hFd : HasFDerivAt F (OrthogonalPlane x).subtypeL 0 := by
    have hD : HasFDerivAt H (OrthogonalPlane x).subtypeL (N.symm (0 : E)) := by
      rw [hInv0]
      exact hHder
    have hd := hD.comp (0 : E) hInv_der
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have hPlace (u : E) : F u = actualAxialCoadjointOrbit x (R u) := rfl
  have hFP (u : E) (hu : u ∈ J) : P (F u) = u := N.right_inv (hJN hu)
  have hPos (u : E) (hu : u ∈ J) : 0 < inner ℝ x (F u) := hWsub (hJI hu).2.2
  have hNorm (u : E) : inner ℝ (F u) (F u) = inner ℝ x x :=
    trueOrbit_norm_sq x (R u)
  have hWin (u : E) (hu : u ∈ J) : F u ∈ axialSphereWindow x hx J :=
    ⟨hPos u hu,(hFP u hu).symm ▸ hu⟩
  have hSphere : {y : Position | inner ℝ y y = inner ℝ x x} ∩ axialSphereWindow x hx J =
      F '' J := by
    ext y
    constructor
    · rintro ⟨hy,hwy⟩
      have hPy : P y ∈ J := hwy.2
      refine ⟨P y,hPy,?_⟩
      exact axialPositiveSphere_project_injective x hx (hPos (P y) hPy) hwy.1
        ((hNorm (P y)).trans hy.symm) (hFP (P y) hPy)
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hNorm u,hWin u hu⟩
  refine ⟨⟨J,F,R,hJ,h0J,hFs,hF0,hFd,hRs,hR0,(fun u _ => hPlace u),hFP,?_,hSphere⟩⟩
  ext y
  constructor
  · rintro ⟨⟨g,rfl⟩,hw⟩
    have h : actualAxialCoadjointOrbit x g ∈
        {y : Position | inner ℝ y y = inner ℝ x x} ∩ axialSphereWindow x hx J :=
      ⟨trueOrbit_norm_sq x g,hw⟩
    rwa [hSphere] at h
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨R u,(hPlace u).symm⟩,hWin u hu⟩

abbrev ActualAxialOrbit (x : Position) := Set.range (actualAxialCoadjointOrbit x)

namespace NativeSO3CoadjointSpherePatch

variable {x : Position} {hx : x ≠ 0} (A : NativeSO3CoadjointSpherePatch x hx)

private theorem parameter_in_actual_orbit (u : OrthogonalPlane x) (hu : u ∈ A.coordinates) :
    A.parameter u ∈ ActualAxialOrbit x :=
  ⟨A.representatives u,(A.native_placement u hu).symm⟩

private def inversePoint (u : OrthogonalPlane x) : ActualAxialOrbit x := by
  classical
  exact if hu : u ∈ A.coordinates then ⟨A.parameter u,A.parameter_in_actual_orbit u hu⟩
    else ⟨A.parameter 0,A.parameter_in_actual_orbit 0 A.center_coordinates⟩

private theorem inversePoint_val (u : OrthogonalPlane x) (hu : u ∈ A.coordinates) :
    (A.inversePoint u).val = A.parameter u := by
  rw [inversePoint,dif_pos hu]

/-- The chart is an actual open partial homeomorphism of the subtype
of the original native orbit, with no artificially changed topology. -/
def localOrbitChart : OpenPartialHomeomorph (ActualAxialOrbit x) (OrthogonalPlane x) where
  toPartialEquiv :=
    { toFun := fun y => axialPlaneProjection x hx y.val
      invFun := A.inversePoint
      source := Subtype.val ⁻¹' axialSphereWindow x hx A.coordinates
      target := A.coordinates
      map_source' := fun y hy => hy.2
      map_target' := by
        intro u hu
        change (A.inversePoint u).val ∈ axialSphereWindow x hx A.coordinates
        rw [A.inversePoint_val u hu]
        have h : A.parameter u ∈ A.parameter '' A.coordinates := ⟨u,hu,rfl⟩
        rw [← A.true_orbit_intersection] at h
        exact h.2
      left_inv' := by
        intro y hy
        apply Subtype.ext
        have hq : axialPlaneProjection x hx y.val ∈ A.coordinates := hy.2
        rw [A.inversePoint_val _ hq]
        have hm : y.val ∈ Set.range (actualAxialCoadjointOrbit x) ∩
            axialSphereWindow x hx A.coordinates := ⟨y.property,hy⟩
        rw [A.true_orbit_intersection] at hm
        obtain ⟨u,hu,he⟩ := hm
        rw [← he,A.onto_coordinates u hu]
      right_inv' := by
        intro u hu
        rw [A.inversePoint_val u hu,A.onto_coordinates u hu] }
  open_source := (axialSphereWindow_open x hx A.coordinates_open).preimage continuous_subtype_val
  open_target := A.coordinates_open
  continuousOn_toFun :=
    ((axialPlaneProjection x hx).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact A.parameter_smooth.continuousOn.congr (fun u hu => A.inversePoint_val u hu)

theorem localOrbitChart_inverse_ambient_apply (u : OrthogonalPlane x) (hu : u ∈ A.coordinates) :
    (A.localOrbitChart.symm u).val = A.parameter u := A.inversePoint_val u hu

/-- The literal ambient realization of the inverse chart is smooth
on the whole target and its center derivative is the orthogonal
inclusion into the original axial carrier. -/
theorem localOrbitChart_inverse_ambient_smooth :
    ContDiffOn ℝ ∞ (fun u => (A.localOrbitChart.symm u).val) A.coordinates :=
  A.parameter_smooth.congr (fun u hu => A.inversePoint_val u hu)

theorem localOrbitChart_inverse_ambient_center_tangent :
    HasFDerivAt (fun u => (A.localOrbitChart.symm u).val) (OrthogonalPlane x).subtypeL 0 := by
  refine A.parameter_tangent.congr_of_eventuallyEq ?_
  filter_upwards [A.coordinates_open.mem_nhds A.center_coordinates] with u hu
  exact A.inversePoint_val u hu

end NativeSO3CoadjointSpherePatch

#print axioms axialPlaneProjection_decompose
#print axioms axialPositiveSphere_project_injective
#print axioms gramSkewAt_eq_actual_native_orbit_derivative
#print axioms actualGramOrbit_geometric_parameter_jet
#print axioms actual_so3_coadjoint_exists_local_sphere_patch
#print axioms NativeSO3CoadjointSpherePatch.localOrbitChart
#print axioms NativeSO3CoadjointSpherePatch.localOrbitChart_inverse_ambient_smooth
#print axioms NativeSO3CoadjointSpherePatch.localOrbitChart_inverse_ambient_center_tangent
end CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
