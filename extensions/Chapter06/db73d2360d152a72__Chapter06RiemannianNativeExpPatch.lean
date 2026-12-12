import CannasHarness.Chapter06RiemannianActualOverlapFlow

/-! Each original coordinate spray defines a smooth open exponential
patch on the genuine tangent bundle. Actual tangent transition
functions identify these maps locally along the common zero section. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))

omit [FiniteDimensional ℝ E] [T2Space M] in
def tangentZero (p : M) : TangentBundle IE M := ⟨p,0⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
abbrev nativePhaseChart (p : M) : PartialEquiv (TangentBundle IE M) (E × E) :=
  extChartAt IT (tangentZero p)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma nativePhaseChart_source (p : M) (z : TangentBundle IE M) :
    z ∈ (nativePhaseChart p).source ↔ z.proj ∈ (extChartAt IE p).source := by
  let e := trivializationAt E (TangentSpace IE) p
  let c := extChartAt IE p
  have heq : e.baseSet = c.source := by simp only [e,c,TangentBundle.trivializationAt_baseSet,extChartAt_source]
  have hE : (nativePhaseChart p) = e.toPartialEquiv ≫ c.prod (PartialEquiv.refl E) :=
    FiberBundle.extChartAt (IB := IE) (tangentZero p)
  rw [hE,PartialEquiv.trans_source]
  constructor
  · intro h
    have hBase : z.proj ∈ e.baseSet := by
      have hs : z ∈ e.source := h.1
      rwa [e.source_eq] at hs
    rwa [heq] at hBase
  · intro h
    have he : z.proj ∈ e.baseSet := heq.symm ▸ h
    have hz : z ∈ e.source := by rw [e.source_eq]; exact he
    refine ⟨hz,?_⟩
    change (e z).1 ∈ c.source ∧ (e z).2 ∈ (PartialEquiv.refl E).source
    exact ⟨(e.coe_fst' he).symm ▸ h,by simp⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma nativePhaseChart_apply (p : M) (z : TangentBundle IE M) (h : z.proj ∈ (extChartAt IE p).source) :
    nativePhaseChart p z = (extChartAt IE p z.proj, (trivializationAt E (TangentSpace IE) p z).2) := by
  let e := trivializationAt E (TangentSpace IE) p
  have he : z.proj ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using h
  have hE : (nativePhaseChart p) = e.toPartialEquiv ≫ (extChartAt IE p).prod (PartialEquiv.refl E) :=
    FiberBundle.extChartAt (IB := IE) (tangentZero p)
  rw [hE]
  change (extChartAt IE p (e z).1,(e z).2) = (extChartAt IE p z.proj,(e z).2)
  rw [e.coe_fst' he]

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma nativePhaseChart_zero (p x : M) (h : x ∈ (extChartAt IE p).source) :
    nativePhaseChart p (tangentZero x) = (extChartAt IE p x,0) := by
  let e := trivializationAt E (TangentSpace IE) p
  have he : x ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using h
  rw [nativePhaseChart_apply p (tangentZero x) h]
  change (extChartAt IE p x,(e (⟨x,0⟩ : TangentBundle IE M)).2) = (extChartAt IE p x,0)
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,map_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma nativePhaseChart_smooth (p : M) :
    ContMDiffOn IT 𝓘(ℝ,E × E) ∞ (nativePhaseChart (E := E) p) (nativePhaseChart (E := E) p).source := by
  change ContMDiffOn IT 𝓘(ℝ,E × E) ∞ (extChartAt IT (tangentZero p)) (extChartAt IT (tangentZero p)).source
  rw [extChartAt_source]
  simpa only [modelWithCornersSelf_prod] using
    (contMDiffOn_extChartAt (I := IT) (x := tangentZero p) (n := ∞))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem nativePhaseChart_actualChange (p q : M) (z : TangentBundle IE M)
    (hp : z.proj ∈ (extChartAt IE p).source) (hq : z.proj ∈ (extChartAt IE q).source) :
    actualPhaseChange (E := E) p q (nativePhaseChart p z) = nativePhaseChart q z := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  let m := z.proj
  let ep := trivializationAt E (TangentSpace IE) p
  let eq := trivializationAt E (TangentSpace IE) q
  let y := c m
  let v := (ep z).2
  have hy : y ∈ actualOverlap (E := E) p q := by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c m) ∈ d.source
    rw [c.left_inv hp]
    exact hq
  have hQ : actualChange (E := E) p q y = d m := congrArg d (c.left_inv hp)
  have hd := actualChange_derivative (E := E) p q hy
  have hD := congrArg (fun L : E →L[ℝ] E => L v) hd
  change fderiv ℝ (actualChange (E := E) p q) y v =
    (show E →L[ℝ] E from mfderiv IE IE d (c.symm y)) (mfderiv IE IE c.symm y v) at hD
  have hMp : m ∈ ep.baseSet := by
    simpa only [m,ep,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hp
  have hMq : m ∈ eq.baseSet := by
    simpa only [m,eq,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq
  have hV : chartFrame p v m = z.snd := by
    change ep.symmL ℝ m (ep z).2 = z.snd
    rw [← ep.continuousLinearMapAt_apply_of_mem ℝ hMp, ep.symmL_continuousLinearMapAt hMp]
  have hIv : (show E from mfderiv IE IE c.symm y v) = z.snd := by
    rw [← chartFrame_eq_actual_dinverse p hy.1 v]
    change chartFrame p v (c.symm (c m)) = z.snd
    rw [c.left_inv hp]
    exact hV
  have hOut : (show E →L[ℝ] E from mfderiv IE IE d m) =
      (show E →L[ℝ] E from eq.continuousLinearMapAt ℝ m) :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE)
      (show m ∈ (chartAt E q).source by simpa only [d,extChartAt_source] using hq)).symm
  rw [show c.symm y = m from c.left_inv hp,hOut] at hD
  have hW : fderiv ℝ (actualChange (E := E) p q) y v = (eq z).2 := by
    calc
      _ = eq.continuousLinearMapAt ℝ m z.snd :=
        hD.trans (congrArg (eq.continuousLinearMapAt ℝ m) hIv)
      _ = _ := eq.continuousLinearMapAt_apply_of_mem ℝ hMq z.snd
  rw [nativePhaseChart_apply p z hp,nativePhaseChart_apply q z hq]
  exact Prod.ext hQ hW

variable {G : SmoothRiemannianMetric E M} {p : M}

def nativeExpPatchDomain (A : ActualChartSprayGerm G p) : Set (TangentBundle IE M) :=
  (nativePhaseChart p).source ∩ nativePhaseChart p ⁻¹' A.unitDomain

def nativeExpPatch (A : ActualChartSprayGerm G p) (z : TangentBundle IE M) : M :=
  (extChartAt IE p).symm (A.exp (nativePhaseChart p z))

omit [T2Space M] in
theorem nativeExpPatchDomain_open (A : ActualChartSprayGerm G p) : IsOpen (nativeExpPatchDomain A) :=
  (nativePhaseChart_smooth p).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_source (I := IT) _) A.unitDomain_open

omit [T2Space M] in
theorem nativeExpPatchDomain_zero_center (A : ActualChartSprayGerm G p) :
    tangentZero p ∈ nativeExpPatchDomain A := by
  have hp : p ∈ (extChartAt IE p).source := mem_extChartAt_source p
  refine ⟨(nativePhaseChart_source p (tangentZero p)).2 hp,?_⟩
  change nativePhaseChart p (tangentZero p) ∈ A.unitDomain
  rw [nativePhaseChart_zero p p hp]
  exact A.zero_in_unitDomain

omit [T2Space M] in
theorem nativeExpPatch_smooth (A : ActualChartSprayGerm G p) :
    ContMDiffOn IT IE ∞ (nativeExpPatch A) (nativeExpPatchDomain A) := by
  have hP : ContMDiffOn IT 𝓘(ℝ,E × E) ∞ (nativePhaseChart p) (nativeExpPatchDomain A) :=
    (nativePhaseChart_smooth p).mono inter_subset_left
  have hF : ContMDiffOn IT IE ∞ (A.exp ∘ nativePhaseChart p) (nativeExpPatchDomain A) :=
    A.exp_smooth.contMDiffOn.comp hP inter_subset_right
  exact (contMDiffOn_extChartAt_symm (I := IE) (n := ∞) p).comp hF
    (fun _ hz => A.unitPhase_stays hz.2 (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num))

omit [T2Space M] in
theorem nativeExpPatch_zero (A : ActualChartSprayGerm G p) {x : M}
    (hx : tangentZero x ∈ nativeExpPatchDomain A) : nativeExpPatch A (tangentZero x) = x := by
  have hS := (nativePhaseChart_source p (tangentZero x)).1 hx.1
  change (extChartAt IE p).symm (A.exp (nativePhaseChart p (tangentZero x))) = x
  have hN := hx.2
  change nativePhaseChart p (tangentZero x) ∈ A.unitDomain at hN
  rw [nativePhaseChart_zero p x hS] at hN ⊢
  rw [A.exp_zero hN]
  exact (extChartAt IE p).left_inv hS

#print axioms nativePhaseChart_actualChange
#print axioms nativeExpPatch_smooth
#print axioms nativeExpPatch_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates
