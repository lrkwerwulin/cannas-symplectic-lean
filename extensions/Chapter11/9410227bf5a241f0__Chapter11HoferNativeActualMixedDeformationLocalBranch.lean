import CannasHarness.Chapter11HoferNativeActualParametricZeroBranch

/-! Actual joint time/source deformation of two manifold lifts.
The spatial block is verified at the fixed original collision,
not supplied by an arbitrary coordinate model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "V" => (ℝ×E)
local notation "IP" => 𝓘(ℝ,P)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => ModelWithCorners.prod IR IE

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem native_hofer_actual_fixed_time_smooth_lift_slices
    {I : Set ℝ} {A : Set P} {t : ℝ} (ht : t∈I)
    (a : ℝ×P→ℝ) (u : ℝ×P→M)
    (ha : ContDiffOn ℝ ∞ a (I×ˢA)) (hu : ContMDiffOn ITP IE ∞ u (I×ˢA)) :
    ContDiffOn ℝ ∞ (fun z=>a (t,z)) A ∧ ContMDiffOn IP IE ∞ (fun z=>u (t,z)) A := by
  have hinc : ContDiffOn ℝ ∞ (fun z : P=>(t,z)) A := contDiffOn_const.prodMk contDiffOn_id
  have hm : MapsTo (fun z : P=>(t,z)) A (I×ˢA) := fun _ hx=>⟨ht,hx⟩
  exact ⟨ha.comp hinc hm,hu.comp hinc.contMDiffOn hm⟩

theorem actual_native_hofer_two_moving_lifts_transverse_pair_unique_smooth_continuation
    (hDim : Module.finrank ℝ E=3) {I : Set ℝ} {A B : Set P} {t₀ : ℝ}
    (hI : IsOpen I) (hA : IsOpen A) (hB : IsOpen B) (ht₀ : t₀∈I)
    (a b : ℝ×P→ℝ) (u v : ℝ×P→M) (x y : P) (hx : x∈A) (hy : y∈B)
    (ha : ContDiffOn ℝ ∞ a (I×ˢA)) (hb : ContDiffOn ℝ ∞ b (I×ˢB))
    (hu : ContMDiffOn ITP IE ∞ u (I×ˢA)) (hv : ContMDiffOn ITP IE ∞ v (I×ˢB))
    (hMeet : (a (t₀,x),u (t₀,x))=(b (t₀,y),v (t₀,y)))
    (hU : Injective (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x))
    (hV : Injective (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y))
    (hT : Disjoint (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x).toLinearMap.range
      (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y).toLinearMap.range) :
    ∃ (J : Set ℝ) (W : Set (P×P)) (γ : ℝ→P×P),
      IsOpen J ∧ t₀∈J ∧ IsOpen W ∧ (x,y)∈W ∧ J⊆I ∧ W⊆A×ˢB ∧
      ContDiffOn ℝ ∞ γ J ∧ γ t₀=(x,y) ∧
      ∀ t∈J,γ t∈W ∧ ∀ p∈W,((a (t,p.1),u (t,p.1))=(b (t,p.2),v (t,p.2))↔p=γ t) := by
  let c := u (t₀,x)
  let χ := extChartAt IE c
  let D₁ := (I×ˢA)∩u ⁻¹' χ.source
  let D₂ := (I×ˢB)∩v ⁻¹' χ.source
  let π₁ : ℝ×(P×P)→ℝ×P := fun p=>(p.1,p.2.1)
  let π₂ : ℝ×(P×P)→ℝ×P := fun p=>(p.1,p.2.2)
  let O := π₁ ⁻¹' D₁∩π₂ ⁻¹' D₂
  let F : ℝ×P→V := fun p=>(a p,χ (u p))
  let G : ℝ×P→V := fun p=>(b p,χ (v p))
  let Δ : ℝ×(P×P)→V := fun p=>F (π₁ p)-G (π₂ p)
  have hχo : IsOpen χ.source := isOpen_extChartAt_source (I:=IE) c
  have hD₁ : IsOpen D₁ := hu.continuousOn.isOpen_inter_preimage (hI.prod hA) hχo
  have hD₂ : IsOpen D₂ := hv.continuousOn.isOpen_inter_preimage (hI.prod hB) hχo
  have hπ₁ : ContDiff ℝ ∞ π₁ := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hπ₂ : ContDiff ℝ ∞ π₂ := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hO : IsOpen O := (hD₁.preimage hπ₁.continuous).inter (hD₂.preimage hπ₂.continuous)
  have hχu : u (t₀,x)∈χ.source := mem_extChartAt_source (I:=IE) c
  have hue : v (t₀,y)=c := (congrArg Prod.snd hMeet).symm
  have hχv : v (t₀,y)∈χ.source := hue.symm ▸ hχu
  have hp₀ : (t₀,(x,y))∈O := ⟨⟨⟨ht₀,hx⟩,hχu⟩,⟨⟨ht₀,hy⟩,hχv⟩⟩
  have hχ : ContMDiffOn IE IE ∞ χ χ.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE c) (extChartAt IE c).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hF : ContDiffOn ℝ ∞ F D₁ :=
    (ha.mono inter_subset_left).prodMk ((hχ.comp (hu.mono inter_subset_left) (fun _ h=>h.2)).contDiffOn)
  have hG : ContDiffOn ℝ ∞ G D₂ :=
    (hb.mono inter_subset_left).prodMk ((hχ.comp (hv.mono inter_subset_left) (fun _ h=>h.2)).contDiffOn)
  have hΔ : ContDiffOn ℝ ∞ Δ O :=
    (hF.comp hπ₁.contDiffOn (fun _ h=>h.1)).sub (hG.comp hπ₂.contDiffOn (fun _ h=>h.2))
  obtain ⟨has,hus⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ a u ha hu
  obtain ⟨hbs,hvs⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ b v hb hv
  have hxN := hA.mem_nhds hx
  have hyN := hB.mem_nhds hy
  have hA₁ := native_hofer_actual_lift_in_true_meeting_chart_derivative
    (fun z=>a (t₀,z)) (fun z=>u (t₀,z)) x c rfl
    ((has.contDiffAt hxN).differentiableAt (by simp))
    ((hus.contMDiffAt hxN).mdifferentiableAt (by simp))
  have hA₂ := native_hofer_actual_lift_in_true_meeting_chart_derivative
    (fun z=>b (t₀,z)) (fun z=>v (t₀,z)) y c hue
    ((hbs.contDiffAt hyN).differentiableAt (by simp))
    ((hvs.contMDiffAt hyN).mdifferentiableAt (by simp))
  have hdim : Module.finrank ℝ (P×P)=Module.finrank ℝ V := by
    change Module.finrank ℝ ((ℝ×ℝ)×(ℝ×ℝ))=Module.finrank ℝ (ℝ×E)
    simp [Module.finrank_prod,hDim]
  obtain ⟨L,hL⟩ := native_hofer_transverse_two_parameter_difference_linear_equiv hdim
    _ _ hU hV hT
  have hDsp : HasFDerivAt (fun z : P×P=>Δ (t₀,z)) L.toContinuousLinearMap (x,y) := by
    rw [hL]
    exact native_hofer_two_parameter_difference_has_derivative hA₁ hA₂
  let C := fderiv ℝ Δ (t₀,(x,y))
  have hC : HasFDerivAt Δ C (t₀,(x,y)) :=
    ((hΔ.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
  have hIn : HasFDerivAt (fun q : P×P=>(t₀,q)) (ContinuousLinearMap.inr ℝ ℝ (P×P)) (x,y) :=
    (hasFDerivAt_const t₀ (x,y)).prodMk (hasFDerivAt_id (x,y))
  have hComp := (hC.comp (x,y) hIn).unique hDsp
  have hCL (z : P×P) : C (0,z)=L z := congrArg (fun k : P×P→L[ℝ]V=>k z) hComp
  have hZero (t : ℝ) (p : P×P) (hp : (t,p)∈O) :
      Δ (t,p)=0↔(a (t,p.1),u (t,p.1))=(b (t,p.2),v (t,p.2)) :=
    native_hofer_actual_common_chart_zero_iff_two_lifted_points_equal c
      (fun z=>a (t,z)) (fun z=>b (t,z)) (fun z=>u (t,z)) (fun z=>v (t,z)) p hp.1.2 hp.2.2
  obtain ⟨J,W,γ,hJo,hJ₀,hWo,hW₀,hJO,hγ,hγ₀,hBr⟩ :=
    native_hofer_actual_parametric_zero_unique_smooth_branch hO hp₀ hΔ hC L hCL
      ((hZero t₀ (x,y) hp₀).mpr hMeet)
  refine ⟨J,W,γ,hJo,hJ₀,hWo,hW₀,?_,?_,hγ,hγ₀,?_⟩
  · intro t ht
    have hP : (t,(x,y))∈O := hJO (show (t,(x,y))∈J×ˢW from ⟨ht,hW₀⟩)
    exact hP.1.1.1
  · intro p hp
    have hP : (t₀,p)∈O := hJO (show (t₀,p)∈J×ˢW from ⟨hJ₀,hp⟩)
    exact ⟨hP.1.1.2,hP.2.1.2⟩
  · intro t ht
    exact ⟨(hBr t ht).1,fun p hp=>(hZero t p (hJO ⟨ht,hp⟩)).symm.trans ((hBr t ht).2 p hp)⟩

#print axioms native_hofer_actual_fixed_time_smooth_lift_slices
#print axioms actual_native_hofer_two_moving_lifts_transverse_pair_unique_smooth_continuation
end CannasHarness.Smooth.Ch11HoferNativeIntersection
