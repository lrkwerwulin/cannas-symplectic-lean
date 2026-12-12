import CannasHarness.Chapter21ActualHW16UnitaryOrbitLocalFactor
import CannasHarness.Chapter21ActualHW16HermitianCompactOrbit

/-! Actual embedded Hermitian conjugacy classes, as genuine ambient
coordinate zero-slices. The matrix-valued local inverse lift is constructed,
not assumed. This does not yet build a global manifold atlas or an orbit form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open NormedSpace
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] hw16MatrixFiniteDimensional_real hw16HermitianFiniteDimensional_real
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

def hw16OrbitSlicePoint (ξ : H) (v : hw16LiftableOrbitVelocities ξ) : H :=
  hw16OrbitSliceUnitary ξ v • ξ

theorem hw16OrbitSlicePoint_zero (ξ : H) : hw16OrbitSlicePoint ξ 0 = ξ := by
  rw [hw16OrbitSlicePoint,hw16OrbitSliceUnitary_zero,one_smul]

theorem hw16OrbitSlicePoint_analytic (ξ : H) :
    ContDiff ℝ ω (hw16OrbitSlicePoint ξ) := by
  let A : hw16LiftableOrbitVelocities ξ → M := fun v => hw16OrbitSliceUnitary ξ v
  let J : M →L[ℝ] M := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
  let P : M →L[ℝ] H := selfAdjointPartL ℝ M
  have hA : ContDiff ℝ ω A := hw16OrbitSliceUnitary_analytic ξ
  have hJ : ContDiff ℝ ω (J ∘ A) := J.contDiff.comp hA
  have hF : ContDiff ℝ ω (fun v => A v * (ξ:M) * (J ∘ A) v) :=
    (hA.mul contDiff_const).mul hJ
  have he : P ∘ (fun v => A v * (ξ:M) * (J ∘ A) v) = hw16OrbitSlicePoint ξ := by
    funext v
    let w := hw16OrbitSlicePoint ξ v
    change P (A v * (ξ:M) * star (A v)) = w
    rw [Matrix.star_eq_conjTranspose]
    change P (w:M) = w
    apply Subtype.ext
    have h : IsSelfAdjoint (w:M) := selfAdjoint.mem_iff.mp w.property
    exact h.coe_selfAdjointPart_apply ℝ
  rw [← he]
  exact P.contDiff.comp hF

theorem hw16OrbitSlicePoint_hasFDerivAt_zero (ξ : H) :
    HasFDerivAt (hw16OrbitSlicePoint ξ) (hw16LiftableOrbitVelocities ξ).subtypeL 0 := by
  have hh : DifferentiableAt ℝ (hw16OrbitSlicePoint ξ) 0 :=
    (hw16OrbitSlicePoint_analytic ξ).differentiable (by simp) 0
  have hd := hh.hasFDerivAt
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hs : HasDerivAt (fun t : ℝ => t • v) v 0 :=
    by simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hb := hd.comp_hasDerivAt_of_eq 0 hs (zero_smul ℝ v).symm
  let X := hw16SliceSkewCLM ξ v
  have hX : Xᴴ = -X := hw16SkewMatrix (hw16VelocitySection ξ v)
  have he : hw16OrbitSlicePoint ξ ∘ (fun t : ℝ => t • v) =
       hw16ActualHermitianOrbit X hX ξ := by
    funext t
    change hw16OrbitSliceUnitary ξ (t • v) • ξ = hw16UnitaryExpCurve X hX t • ξ
    apply congrArg (fun A : U => A • ξ)
    apply Subtype.ext
    rw [hw16OrbitSliceUnitary_coe,map_smul]
    rfl
  have hg : hw16HermitianGenerator X hX ξ = (v:H) :=
    congrArg Subtype.val (hw16VelocitySection_project ξ v)
  rw [he] at hb
  have hv := homework16_5_actual_Hermitian_conjugation_generator X hX ξ
  rw [hg] at hv
  change fderiv ℝ (hw16OrbitSlicePoint ξ) 0 v = (v:H)
  exact hb.unique hv

def hw16OrbitAmbientSlice (ξ : H) (P : Submodule ℝ H)
    (q : hw16LiftableOrbitVelocities ξ × P) : H := hw16OrbitSlicePoint ξ q.1 + (q.2 : H)

theorem hw16OrbitAmbientSlice_zero (ξ : H) (P : Submodule ℝ H) :
    hw16OrbitAmbientSlice ξ P 0 = ξ := by
  change hw16OrbitSlicePoint ξ 0 + (0:H) = ξ
  rw [hw16OrbitSlicePoint_zero,add_zero]

theorem hw16OrbitAmbientSlice_analytic (ξ : H) (P : Submodule ℝ H) :
    ContDiff ℝ ω (hw16OrbitAmbientSlice ξ P) :=
  ((hw16OrbitSlicePoint_analytic ξ).comp contDiff_fst).add
    (P.subtypeL.contDiff.comp contDiff_snd)

def hw16OrbitAmbientLinear (ξ : H) (P : Submodule ℝ H)
    (hp : IsCompl (hw16LiftableOrbitVelocities ξ) P) :
    (hw16LiftableOrbitVelocities ξ × P) ≃L[ℝ] H :=
  ((hw16LiftableOrbitVelocities ξ).prodEquivOfIsCompl P hp).toContinuousLinearEquiv

theorem hw16OrbitAmbientSlice_hasFDerivAt_zero (ξ : H) (P : Submodule ℝ H)
    (hp : IsCompl (hw16LiftableOrbitVelocities ξ) P) :
    HasFDerivAt (hw16OrbitAmbientSlice ξ P)
      ((hw16OrbitAmbientLinear ξ P hp) : (hw16LiftableOrbitVelocities ξ × P) →L[ℝ] H) 0 := by
  let T := hw16LiftableOrbitVelocities ξ
  let F := ContinuousLinearMap.fst ℝ T P
  let S := ContinuousLinearMap.snd ℝ T P
  have hf : HasFDerivAt (hw16OrbitSlicePoint ξ) T.subtypeL (F 0) := by
    rw [map_zero]
    exact hw16OrbitSlicePoint_hasFDerivAt_zero ξ
  have hh := (hf.comp 0 F.hasFDerivAt).add ((P.subtypeL.comp S).hasFDerivAt (x := 0))
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro q
  rfl

/-- A native ambient open chart taking the genuine unitary orbit to a linear
zero-section, with an ambient-smooth, locally defined unitary representative. -/
structure Hw16ActualHermitianOrbitSlice (ξ : H) where
  normal : Submodule ℝ H
  complement : IsCompl (hw16LiftableOrbitVelocities ξ) normal
  chart : OpenPartialHomeomorph (hw16LiftableOrbitVelocities ξ × normal) H
  base_mem : ξ ∈ chart.target
  chart_base : chart.symm ξ = 0
  chart_smooth : ContDiffOn ℝ ∞ chart chart.source
  chart_inv_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  straightens : ∀ η ∈ chart.target, η ∈ MulAction.orbit U ξ ↔ (chart.symm η).2 = 0
  lift : H → U
  lift_smooth : ContDiffOn ℝ ∞ (fun η => (lift η : M)) chart.target
  lift_base : lift ξ = 1
  lift_eq : ∀ η ∈ chart.target, η ∈ MulAction.orbit U ξ → lift η • ξ = η

theorem homework16_3_actual_hermitian_orbit_ambient_slice (ξ : H) :
    Nonempty (Hw16ActualHermitianOrbitSlice ξ) := by
  obtain ⟨P,hP⟩ := Submodule.exists_isCompl (hw16LiftableOrbitVelocities ξ)
  let T := hw16LiftableOrbitVelocities ξ
  let F := hw16OrbitAmbientSlice ξ P
  let D := hw16OrbitAmbientLinear ξ P hP
  have hF0 : F 0 = ξ := hw16OrbitAmbientSlice_zero ξ P
  have hA : ContDiff ℝ ω F := hw16OrbitAmbientSlice_analytic ξ P
  have hD : HasFDerivAt F (D : (T × P) →L[ℝ] H) 0 :=
    hw16OrbitAmbientSlice_hasFDerivAt_zero ξ P hP
  let hF : ContDiffAt ℝ ω F 0 := hA.contDiffAt
  let e : OpenPartialHomeomorph (T × P) H := hF.toOpenPartialHomeomorph F hD (by simp)
  have hO : (0 : T × P) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hξ : ξ ∈ e.target := by
    rw [← hF0]
    exact e.map_source hO
  have hE : e.symm ξ = 0 := by
    rw [← hF0]
    exact e.left_inv hO
  have hi : ContDiffAt ℝ ω e.symm ξ := by
    rw [← hF0]
    exact hF.to_localInverse hD (by simp)
  obtain ⟨G,hG,hGdiff⟩ := hi.contDiffOn (m := ∞) le_top (fun _ => rfl)
  obtain ⟨I,hIG,hIo,hIξ⟩ := mem_nhds_iff.mp hG
  let N : Set T := (fun v : T => (v,(0:P))) ⁻¹' e.source
  have hNo : IsOpen N := e.open_source.preimage (continuous_id.prodMk continuous_const)
  have hN0 : (0:T) ∈ N := hO
  obtain ⟨V,hVo,hV0,hV⟩ := hw16ActualUnitary_local_transverse_parameters ξ hNo hN0
  obtain ⟨W,hWo,hWξ,hW⟩ := hw16ActualHermitianOrbit_representatives_near_identity ξ hVo hV0
  let Y := (e.target ∩ I) ∩ W
  have hYo : IsOpen Y := (e.open_target.inter hIo).inter hWo
  let a := (e.symm.restrOpen Y hYo).symm
  have ha : a.target = e.target ∩ Y := rfl
  have haξ : ξ ∈ a.target := by
    rw [ha]
    exact ⟨hξ,⟨hξ,hIξ⟩,hWξ⟩
  let s : H → U := fun η => hw16OrbitSliceUnitary ξ (a.symm η).1
  have hOrb : ∀ η ∈ a.target, η ∈ MulAction.orbit U ξ ↔ (a.symm η).2 = 0 := by
    intro η hη
    rw [ha] at hη
    change η ∈ MulAction.orbit U ξ ↔ (e.symm η).2 = 0
    constructor
    · intro ho
      obtain ⟨A,hAV,hAη⟩ := hW (show η ∈ W ∩ MulAction.orbit U ξ from ⟨hη.2.2,ho⟩)
      obtain ⟨v,hv,he⟩ := hV A hAV
      have hv' : (v,(0:P)) ∈ e.source := hv
      have hη' : e (v,(0:P)) = η := by
        change hw16OrbitSlicePoint ξ v + (0:H) = η
        rw [add_zero,hw16OrbitSlicePoint,← he]
        exact hAη
      have eq := e.left_inv hv'
      rw [hη'] at eq
      exact congrArg Prod.snd eq
    · intro hy
      refine ⟨hw16OrbitSliceUnitary ξ (e.symm η).1,?_⟩
      have eq := e.right_inv hη.1
      change hw16OrbitSlicePoint ξ (e.symm η).1 + ((e.symm η).2:H) = η at eq
      rw [hy] at eq
      simpa only [Submodule.coe_zero,add_zero,hw16OrbitSlicePoint] using eq
  have hiS : ContDiffOn ℝ ∞ a.symm a.target := by
    change ContDiffOn ℝ ∞ e.symm a.target
    apply hGdiff.mono
    intro η hη
    rw [ha] at hη
    exact hIG hη.2.1.2
  refine ⟨⟨P,hP,a,haξ,hE,?_,hiS,hOrb,s,?_,?_,?_⟩⟩
  · exact (hA.of_le le_top).contDiffOn
  · have hs := ((hw16OrbitSliceUnitary_smooth ξ).comp_contDiffOn (contDiff_fst.comp_contDiffOn hiS))
    exact hs
  · change hw16OrbitSliceUnitary ξ (e.symm ξ).1 = 1
    rw [hE]
    exact hw16OrbitSliceUnitary_zero ξ
  · intro η hη ho
    have hy := (hOrb η hη).1 ho
    have hT : η ∈ e.target := by
      rw [ha] at hη
      exact hη.1
    have eq := e.right_inv hT
    change hw16OrbitSlicePoint ξ (a.symm η).1 + ((a.symm η).2:H) = η at eq
    rw [hy] at eq
    simpa only [Submodule.coe_zero,add_zero,hw16OrbitSlicePoint] using eq

/-- The same fixed conjugacy class is straightened at every one of its
points, with a smoothly chosen actual unitary lift from the fixed base. -/
theorem hw16ActualHermitianOrbit_slice_at_member (ξ η : H) (hη : η ∈ MulAction.orbit U ξ) :
    ∃ A : Hw16ActualHermitianOrbitSlice η, ∃ lift : H → U,
      ContDiffOn ℝ ∞ (fun z => (lift z : M)) A.chart.target ∧
      (∀ z ∈ A.chart.target, z ∈ MulAction.orbit U ξ ↔ (A.chart.symm z).2 = 0) ∧
      (∀ z ∈ A.chart.target, z ∈ MulAction.orbit U ξ → lift z • ξ = z) := by
  obtain ⟨S⟩ := homework16_3_actual_hermitian_orbit_ambient_slice η
  obtain ⟨A,hA⟩ := (MulAction.mem_orbit_iff.mp hη)
  have hOrb : MulAction.orbit U η = MulAction.orbit U ξ := MulAction.orbit_eq_iff.mpr hη
  refine ⟨S,fun z => S.lift z * A,S.lift_smooth.mul contDiffOn_const,?_,?_⟩
  · intro z hz
    rw [← hOrb]
    exact S.straightens z hz
  · intro z hz hzo
    rw [mul_smul,hA]
    exact S.lift_eq z hz (hOrb.symm ▸ hzo)

/-- Without assuming any lift, an arbitrary ambient-differentiable curve
that stays locally in the actual conjugacy class differentiates to the
same intrinsic tangent submodule. -/
theorem hw16ActualHermitianOrbit_tangent_velocity_iff (ξ v : H) :
    v ∈ hw16LiftableOrbitVelocities ξ ↔
      ∃ c : ℝ → H, c 0 = ξ ∧ HasDerivAt c v 0 ∧
        ∀ᶠ t : ℝ in 𝓝 (0:ℝ), c t ∈ MulAction.orbit U ξ := by
  constructor
  · intro hv
    obtain ⟨A,hA0,_,hA⟩ := (hw16Mem_liftableOrbitVelocities_iff ξ v).1 hv
    refine ⟨fun t => A t • ξ,?_,hA,Filter.Eventually.of_forall fun t => ⟨A t,rfl⟩⟩
    change A 0 • ξ = ξ
    rw [hA0,one_smul]
  · rintro ⟨c,h0,hc,hO⟩
    obtain ⟨S⟩ := homework16_3_actual_hermitian_orbit_ambient_slice ξ
    let A : ℝ → U := S.lift ∘ c
    have hA0 : A 0 = 1 := by
      change S.lift (c 0) = 1
      exact h0 ▸ S.lift_base
    have hDiff : DifferentiableAt ℝ (fun η => (S.lift η : M)) (c 0) := by
      rw [h0]
      exact (S.lift_smooth.contDiffAt (S.chart.open_target.mem_nhds S.base_mem)).differentiableAt (by simp)
    have hDA : DifferentiableAt ℝ (fun t => (A t : M)) 0 :=
      hDiff.comp 0 hc.differentiableAt
    have hA := hDA.hasDerivAt
    let X : skewAdjoint M :=
      ⟨deriv (fun t => (A t : M)) 0,skewAdjoint.mem_iff.mp <|
        skewAdjoint.mem_iff.mpr ((Matrix.star_eq_conjTranspose _).trans
          (hw16UnitaryCurve_velocity_skew A hA0 _ hA))⟩
    have hT : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), c t ∈ S.chart.target := by
      apply hc.continuousAt
      rw [h0]
      exact S.chart.open_target.mem_nhds S.base_mem
    have he : (fun t => A t • ξ) =ᶠ[𝓝 (0:ℝ)] c := by
      filter_upwards [hO,hT] with t h1 h2
      exact S.lift_eq (c t) h2 h1
    have hv := (hw16HermitianOrbitCurve_hasDerivAt ξ A hA0 X hA).congr_of_eventuallyEq he.symm
    exact ⟨X,hv.unique hc⟩

#print axioms hw16ActualHermitianOrbit_slice_at_member
#print axioms hw16ActualHermitianOrbit_tangent_velocity_iff

#print axioms hw16OrbitSlicePoint_hasFDerivAt_zero
#print axioms hw16OrbitAmbientSlice_hasFDerivAt_zero
#print axioms homework16_3_actual_hermitian_orbit_ambient_slice
end CannasHarness.Smooth.Ch21HW16
