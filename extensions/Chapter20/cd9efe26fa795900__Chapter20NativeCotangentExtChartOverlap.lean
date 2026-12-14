import CannasHarness.Chapter20ActualOpenLegendreOverlap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
Cannas da Silva §20.3, PDF131 p.123 b004–b005: identify the literal
cotangent partial coordinate transition with the actual atlas coordinates
of the native stock cotangent Hom bundle over a boundaryless smooth manifold.
No global Legendre or Hamiltonian atlas is constructed here.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeCotangentExtChartOverlap

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "D" => Covector E
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)

/-- The actual native cotangent type: the stock Hom bundle into the trivial
real line; no new fiber, topology, or charted-space instance is supplied. -/
abbrev CotFiber (x : M) := TangentSpace IE x →L[ℝ] Bundle.Trivial M ℝ x
abbrev NativeCot := TotalSpace D (fun x : M => CotFiber (E := E) x)

def zeroCot (p : M) : NativeCot (E := E) (M := M) := ⟨p,0⟩

def cotChart (p : M) :
    OpenPartialHomeomorph (NativeCot (E := E) (M := M)) (ModelProd E D) :=
  chartAt (ModelProd E D) (zeroCot p)

def cotExtChart (p : M) :
    PartialEquiv (NativeCot (E := E) (M := M)) (E × D) :=
  extChartAt IP (zeroCot p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem baseExt_apply (p x : M) : extChartAt IE p x = chartAt E p x := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem baseExt_symm_apply (p : M) (y : E) :
    (extChartAt IE p).symm y = (chartAt E p).symm y := rfl

theorem cotExt_apply (p : M) (z : NativeCot (E := E) (M := M)) :
    cotExtChart p z = cotChart p z := by
  change extChartAt IP (zeroCot p) z = _
  rw [extChartAt_coe]
  let w := cotChart p z
  change IP w = w
  cases w
  rfl

theorem cotExt_symm_apply (p : M) (y : E × D) :
    (cotExtChart p).symm y = (cotChart p).symm y := by
  change (extChartAt IP (zeroCot p)).symm y = _
  rw [extChartAt_coe_symm]
  cases y
  rfl

theorem cotExt_toPartialEquiv (p : M) :
    cotExtChart (E := E) p = (cotChart (E := E) p).toPartialEquiv := by
  apply PartialEquiv.ext
  · exact cotExt_apply p
  · exact cotExt_symm_apply p
  · exact extChartAt_source IP (zeroCot p)

def nativeBaseOverlap (p q : M) : Overlap E E where
  e := (chartAt E p).symm.trans (chartAt E q)
  forwardSmooth := by
    have hp : ContMDiffOn IE IE ∞ (chartAt E p).symm (chartAt E p).target :=
      contMDiffOn_chart_symm
    have hq : ContMDiffOn IE IE ∞ (chartAt E q) (chartAt E q).source :=
      contMDiffOn_chart
    rw [OpenPartialHomeomorph.trans_source]
    exact (hq.comp (hp.mono inter_subset_left) inter_subset_right).contDiffOn
  backwardSmooth := by
    have hq : ContMDiffOn IE IE ∞ (chartAt E q).symm (chartAt E q).target :=
      contMDiffOn_chart_symm
    have hp : ContMDiffOn IE IE ∞ (chartAt E p) (chartAt E p).source :=
      contMDiffOn_chart
    change ContDiffOn ℝ ∞ ((chartAt E q).symm.trans (chartAt E p))
      ((chartAt E q).symm.trans (chartAt E p)).source
    rw [OpenPartialHomeomorph.trans_source]
    exact (hp.comp (hq.mono inter_subset_left) inter_subset_right).contDiffOn

theorem nativeBaseOverlap_source (p q : M) :
    (nativeBaseOverlap (E := E) p q).e.source =
      (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source :=
  OpenPartialHomeomorph.trans_source _ _

theorem nativeBaseOverlap_target (p q : M) :
    (nativeBaseOverlap (E := E) p q).e.target =
      (chartAt E q).target ∩ (chartAt E q).symm ⁻¹' (chartAt E p).source :=
  OpenPartialHomeomorph.trans_target _ _

theorem nativeHom_baseSet (p : M) :
    (trivializationAt D (fun x : M => CotFiber (E := E) x) p).baseSet =
      (chartAt E p).source := by
  rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
  simp

theorem cotChart_native_trivialization (p : M) :
    cotChart (E := E) p =
      (trivializationAt D (fun x : M => CotFiber (E := E) x) p).toOpenPartialHomeomorph.trans
        ((chartAt E p).prod (OpenPartialHomeomorph.refl D)) :=
  FiberBundle.chartedSpace_chartAt (zeroCot (E := E) p)

theorem cotChart_source (p : M) :
    (cotChart (E := E) p).source =
      (fun z : NativeCot (E := E) (M := M) => z.proj) ⁻¹' (chartAt E p).source := by
  rw [cotChart_native_trivialization, OpenPartialHomeomorph.trans_source]
  let T := trivializationAt D (fun x : M => CotFiber (E := E) x) p
  ext z
  change z ∈ T.source ∧ ((T z).1 ∈ (chartAt E p).source ∧ (T z).2 ∈ (univ : Set D)) ↔
    z.proj ∈ (chartAt E p).source
  constructor
  · intro h
    have hb := T.mem_source.mp h.1
    simpa only [T,nativeHom_baseSet] using hb
  · intro hz
    have hb : z.proj ∈ T.baseSet := by simpa only [T,nativeHom_baseSet] using hz
    have hT := T.mem_source.mpr hb
    exact ⟨hT, ⟨(T.coe_fst hT).symm ▸ hz,trivial⟩⟩

theorem cotChart_target (p : M) :
    (cotChart (E := E) p).target = (chartAt E p).target ×ˢ (univ : Set D) := by
  rw [cotChart_native_trivialization, OpenPartialHomeomorph.trans_target]
  let T := trivializationAt D (fun x : M => CotFiber (E := E) x) p
  ext y
  change (y.1 ∈ (chartAt E p).target ∧ y.2 ∈ (univ : Set D)) ∧
      ((chartAt E p).symm y.1,y.2) ∈ T.target ↔
    (y.1 ∈ (chartAt E p).target ∧ y.2 ∈ (univ : Set D))
  rw [T.target_eq]
  constructor
  · exact And.left
  · intro h
    have hb : (chartAt E p).symm y.1 ∈ T.baseSet := by
      simpa only [T,nativeHom_baseSet] using (chartAt E p).map_target h.1
    exact ⟨h, ⟨hb,trivial⟩⟩

theorem cotChart_inverse_base (p : M) {y : ModelProd E D}
    (hy : y ∈ (cotChart (E := E) p).target) :
    ((cotChart (E := E) p).symm y).proj = (chartAt E p).symm y.1 :=
  FiberBundle.chartedSpace_chartAt_symm_fst (zeroCot (E := E) p) y hy

/-- The original stock Hom chart has the covector of the actual native fiber
composed with the genuine derivative of the inverse base chart. -/
theorem cotChart_explicit (p : M) (z : NativeCot (E := E) (M := M))
    (hz : z.proj ∈ (chartAt E p).source) :
    cotChart p z =
      (chartAt E p z.proj,
       z.snd.comp (mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj))) := by
  have h := hom_chart (F₁ := E) (F₂ := ℝ) (E₁ := TangentSpace IE)
    (E₂ := Bundle.Trivial M ℝ) (HB := E) (zeroCot (E := E) p) z
  change cotChart p z =
    (chartAt E p z.proj, ContinuousLinearMap.inCoordinates E (TangentSpace IE)
      ℝ (Bundle.Trivial M ℝ) p z.proj p z.proj z.snd) at h
  rw [h]
  apply Prod.ext
  · rfl
  have hD : (trivializationAt E (TangentSpace IE) p).symmL ℝ z.proj =
      mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj) := by
    simpa only [extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp]
      using (TangentBundle.symmL_trivializationAt (I := IE) hz)
  change ContinuousLinearMap.inCoordinates E (TangentSpace IE) ℝ (Bundle.Trivial M ℝ)
    p z.proj p z.proj z.snd =
      z.snd.comp (mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj))
  rw [ContinuousLinearMap.inCoordinates,hD]
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ z.proj
      (z.snd (mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj) u)) =
    z.snd (mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj) u)
  have hId : (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ z.proj =
      ContinuousLinearMap.id ℝ ℝ := Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ z.proj
  exact congrArg (fun A : ℝ →L[ℝ] ℝ =>
    A (z.snd (mfderiv IE IE (chartAt E p).symm (chartAt E p z.proj) u))) hId

theorem inverse_base_transition_jet (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    fderiv ℝ ((nativeBaseOverlap (E := E) p q).e.symm : E → E) (chartAt E q x) =
      (mfderiv IE IE (chartAt E p) x).comp
      (mfderiv IE IE (chartAt E q).symm (chartAt E q x)) := by
  let e := chartAt E p
  let d := chartAt E q
  have hd : ContMDiffOn IE IE ∞ d.symm d.target := contMDiffOn_chart_symm
  have hda : MDifferentiableAt IE IE d.symm (d x) :=
    (hd.contMDiffAt (d.open_target.mem_nhds (d.map_source hq))).mdifferentiableAt (by simp)
  have he : ContMDiffOn IE IE ∞ e e.source := contMDiffOn_chart
  have hea : MDifferentiableAt IE IE e (d.symm (d x)) := by
    rw [d.left_inv hq]
    exact (he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (d x) hea hda
  rw [mfderiv_eq_fderiv,d.left_inv hq] at h
  exact h

/-- Both charts represent the same native covector over the same manifold
point; the actual derivative-based overlap carries its first coordinates to
its second coordinates. -/
theorem actual_cotangent_atlas_fiber_change (p q : M)
    (z : NativeCot (E := E) (M := M))
    (hp : z.proj ∈ (chartAt E p).source) (hq : z.proj ∈ (chartAt E q).source) :
    (nativeBaseOverlap p q).cotangentPartial (cotChart p z) = cotChart q z := by
  rw [cotChart_explicit p z hp,cotChart_explicit q z hq]
  let x := z.proj
  let e := chartAt E p
  let d := chartAt E q
  have hc : (nativeBaseOverlap (E := E) p q).e (e x) = d x :=
    congrArg (fun y => d y) (e.left_inv hp)
  apply Prod.ext
  · exact hc
  · ext v
    change z.snd (mfderiv IE IE e.symm (e x)
      (fderiv ℝ ((nativeBaseOverlap (E := E) p q).e.symm : E → E)
        ((nativeBaseOverlap (E := E) p q).e (e x)) v)) =
      z.snd (mfderiv IE IE d.symm (d x) v)
    rw [hc,inverse_base_transition_jet p q hp hq]
    let T := trivializationAt E (TangentSpace IE) p
    have hB : T.symmL ℝ x = mfderiv IE IE e.symm (e x) := by
      simpa only [T,e,extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp]
        using (TangentBundle.symmL_trivializationAt (I := IE) hp)
    have hA : T.continuousLinearMapAt ℝ x = mfderiv IE IE e x := by
      simpa only [T,e,extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
        using (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hp)
    have hx : x ∈ T.baseSet := by simpa only [T,TangentBundle.trivializationAt_baseSet] using hp
    rw [← hB]
    change z.snd (T.symmL ℝ x (mfderiv IE IE e x (mfderiv IE IE d.symm (d x) v))) =
      z.snd (mfderiv IE IE d.symm (d x) v)
    rw [← hA]
    exact congrArg (fun u : TangentSpace IE x => z.snd u)
      (T.symmL_continuousLinearMapAt (R := ℝ) hx
        (show TangentSpace IE x from mfderiv IE IE d.symm (d x) v))

def nativeCotTransition (p q : M) : OpenPartialHomeomorph (ModelProd E D) (ModelProd E D) :=
  (cotChart p).symm.trans (cotChart q)

theorem nativeCotTransition_source (p q : M) :
    (nativeCotTransition (E := E) p q).source =
      (nativeBaseOverlap (E := E) p q).cotangentPartial.source := by
  change ((cotChart (E := E) p).symm.trans (cotChart q)).source =
    (nativeBaseOverlap (E := E) p q).e.source ×ˢ univ
  rw [OpenPartialHomeomorph.trans_source,nativeBaseOverlap_source]
  ext y
  change y ∈ (cotChart (E := E) p).target ∧ (cotChart p).symm y ∈ (cotChart q).source ↔
    (y.1 ∈ (chartAt E p).target ∧ (chartAt E p).symm y.1 ∈ (chartAt E q).source) ∧ y.2 ∈ (univ : Set D)
  rw [cotChart_source]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₀ : y.1 ∈ (chartAt E p).target :=
      (show y ∈ (chartAt E p).target ×ˢ (univ : Set D) by rwa [cotChart_target] at h₁).1
    have hX : (chartAt E p).symm y.1 ∈ (chartAt E q).source := by
      rw [← cotChart_inverse_base p h₁]
      exact h₂
    exact ⟨⟨h₀,hX⟩,trivial⟩
  · rintro ⟨⟨h₀,h₂⟩,_⟩
    have h₁ : y ∈ (cotChart (E := E) p).target := by
      rw [cotChart_target]
      exact ⟨h₀,trivial⟩
    refine ⟨h₁,?_⟩
    change ((cotChart (E := E) p).symm y).proj ∈ (chartAt E q).source
    rwa [cotChart_inverse_base p h₁]

theorem nativeCotTransition_target (p q : M) :
    (nativeCotTransition (E := E) p q).target =
      (nativeBaseOverlap (E := E) p q).cotangentPartial.target := by
  change (nativeCotTransition (E := E) q p).source =
    (nativeBaseOverlap (E := E) q p).cotangentPartial.source
  exact nativeCotTransition_source q p

theorem nativeCotTransition_ext_eq (p q : M) :
    (cotExtChart (E := E) p).symm.trans (cotExtChart (E := E) q) =
      (nativeCotTransition (E := E) p q).toPartialEquiv := by
  rw [cotExt_toPartialEquiv,cotExt_toPartialEquiv]
  rfl

theorem actual_extended_cotangent_overlap_domains (p q : M) :
    ((cotExtChart (E := E) p).symm.trans (cotExtChart (E := E) q)).source =
      (nativeBaseOverlap (E := E) p q).cotangentPartial.source ∧
    ((cotExtChart (E := E) p).symm.trans (cotExtChart (E := E) q)).target =
      (nativeBaseOverlap (E := E) p q).cotangentPartial.target := by
  rw [nativeCotTransition_ext_eq]
  exact ⟨nativeCotTransition_source p q,nativeCotTransition_target p q⟩

theorem actual_ext_cotangent_transition_eqOn (p q : M) :
    EqOn ((cotExtChart (E := E) q : NativeCot (E := E) (M := M) → (E × D)) ∘
        (cotExtChart (E := E) p).symm)
      ((nativeBaseOverlap (E := E) p q).cotangentPartial : (E × D) → (E × D))
      (nativeCotTransition (E := E) p q).source := by
  intro y hy
  let z := (cotChart (E := E) p).symm y
  have hs : y ∈ (cotChart (E := E) p).target ∧ z ∈ (cotChart (E := E) q).source := hy
  have hzp : z ∈ (cotChart (E := E) p).source := (cotChart p).map_target hs.1
  have hp : z.proj ∈ (chartAt E p).source := by
    simpa only [cotChart_source,mem_preimage] using hzp
  have hq : z.proj ∈ (chartAt E q).source := by
    simpa only [cotChart_source,mem_preimage] using hs.2
  have hZ : cotChart p z = y := (cotChart p).right_inv hs.1
  change cotExtChart q ((cotExtChart p).symm y) = (nativeBaseOverlap p q).cotangentPartial y
  rw [cotExt_symm_apply,cotExt_apply]
  change cotChart q z = (nativeBaseOverlap p q).cotangentPartial y
  rw [← hZ]
  exact (actual_cotangent_atlas_fiber_change p q z hp hq).symm

/-- The actual chart jet agrees, not only the coordinate map, since the true
overlap is open. -/
theorem actual_ext_cotangent_transition_fderiv (p q : M) {y : E × D}
    (hy : y ∈ (nativeCotTransition (E := E) p q).source) :
    fderiv ℝ ((cotExtChart (E := E) q : NativeCot (E := E) (M := M) → (E × D)) ∘
        (cotExtChart (E := E) p).symm) y =
      fderiv ℝ ((nativeBaseOverlap (E := E) p q).cotangentPartial : (E × D) → (E × D)) y := by
  have hU : IsOpen ((nativeCotTransition (E := E) p q).source : Set (E × D)) :=
    (nativeCotTransition (E := E) p q).open_source
  have he : ((cotExtChart (E := E) q : NativeCot (E := E) (M := M) → (E × D)) ∘
        (cotExtChart (E := E) p).symm) =ᶠ[𝓝 y]
      ((nativeBaseOverlap (E := E) p q).cotangentPartial : (E × D) → (E × D)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (actual_ext_cotangent_transition_eqOn p q)
  exact he.fderiv_eq

#print axioms cotChart_source
#print axioms cotChart_target
#print axioms cotChart_explicit
#print axioms actual_cotangent_atlas_fiber_change
#print axioms nativeCotTransition_source
#print axioms nativeCotTransition_target
#print axioms cotExt_toPartialEquiv
#print axioms actual_extended_cotangent_overlap_domains
#print axioms actual_ext_cotangent_transition_eqOn
#print axioms actual_ext_cotangent_transition_fderiv

end CannasHarness.Chapter20NativeCotangentExtChartOverlap
