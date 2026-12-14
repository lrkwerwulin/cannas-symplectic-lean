import CannasHarness.Chapter18ActualNativeCotangentZeroTimeGerm
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Cannas §2.4, the printed failure of surjectivity of the cotangent
lift: the literal translation by an exact base differential on the
same actual stock cotangent bundle. This file constructs the true
smooth inverse and the intrinsic tautological covector shift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch02ActualExactFiberTranslation

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "D" => Fiber E

/-- Definitional linear-map readout of the actual cotangent fiber. -/
def nativeFiberReadout (z : CR) : D := z.snd

/-- The actual manifold differential on the base, in model-vector type. -/
def nativeFiberDifferential (f : M → ℝ) (x : M) : D := mfderiv IE IR f x

/-- The same original covector, augmented by the true base differential;
the base point itself is unchanged. -/
def nativeExactFiberTranslate (c : ℝ) (f : M → ℝ) (z : CR) : CR :=
  ⟨z.proj, nativeFiberReadout z + c • nativeFiberDifferential f z.proj⟩

def actualFiberChartPotential (a : M) (f : M → ℝ) : E → ℝ :=
  f ∘ (chartAt E a).symm

def exactFiberChartTranslate (c : ℝ) (g : E → ℝ) (w : Phase E) : Phase E :=
  (w.1,w.2 + c • fderiv ℝ g w.1)

theorem actualFiberChartPotential_contDiffAt (a : M) {f : M → ℝ} (hf : ContMDiff IE IR ∞ f)
    {x : E} (hx : x ∈ (chartAt E a).target) :
    ContDiffAt ℝ ∞ (actualFiberChartPotential a f) x :=
  (hf.contMDiffAt.comp x
    ((contMDiffOn_chart_symm (I := IE) (n := ∞) (x := a)).contMDiffAt
      ((chartAt E a).open_target.mem_nhds hx))).contDiffAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem exactFiberChartTranslate_contDiffAt (c : ℝ) {g : E → ℝ} {w : Phase E}
    (hg : ContDiffAt ℝ ∞ g w.1) :
    ContDiffAt ℝ ∞ (exactFiberChartTranslate c g) w := by
  have hD : ContDiffAt ℝ ∞ (fun q : Phase E => fderiv ℝ g q.1) w :=
    (hg.fderiv_right (m := ∞) (by simp)).comp w contDiffAt_fst
  exact contDiffAt_fst.prodMk (contDiffAt_snd.add (hD.const_smul c))

theorem nativeExactFiberTranslate_chart_source (c : ℝ) (f : M → ℝ) (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    nativeExactFiberTranslate c f z ∈ (cotExtChart (E := E) a).source := by
  rw [cotExt_toPartialEquiv]
  change nativeExactFiberTranslate c f z ∈ (cotChart a).source
  rw [cotChart_source]
  exact hz

theorem nativeExactFiberTranslate_cotChart_source (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) : z ∈ (cotExtChart (E := E) a).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart a).source
  rw [cotChart_source]
  exact hz

theorem nativeExactFiberTranslate_chart_smooth (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    ContMDiffAt IC IP ∞ (cotExtChart a) z := by
  have hs : z ∈ (cotChart (E := E) a).source := by rw [cotChart_source]; exact hz
  exact contMDiffAt_extChartAt' (I := IC) (x := zeroCot (E := E) a) hs

private theorem nativeFiberTranslate_chart_coordinates (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart a z =
      (chartAt E a z.proj,
        z.snd.comp (mfderiv IE IE (chartAt E a).symm (chartAt E a z.proj))) :=
  (cotExt_apply a z).trans (cotChart_explicit a z hz)

theorem nativeExactFiberTranslate_in_chart (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (a : M) (z : CR) (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart a (nativeExactFiberTranslate c f z) =
      exactFiberChartTranslate c (actualFiberChartPotential a f) (cotExtChart a z) := by
  let e := chartAt E a
  let x := z.proj
  let q : CR := nativeExactFiberTranslate c f z
  let g : E → ℝ := actualFiberChartPotential a f
  let b : E →L[ℝ] E := mfderiv IE IE e.symm (e x)
  have hF : MDifferentiableAt IE IR f (e.symm (e x)) := by
    rw [e.left_inv hz]
    exact hf.contMDiffAt.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt IE IE e.symm (e x) :=
    (mdifferentiable_chart (I := IE) a).mdifferentiableAt_symm (e.map_source hz)
  have hP : nativeFiberDifferential f (e.symm (e x)) = nativeFiberDifferential f x :=
    congrArg (nativeFiberDifferential (E := E) f) (e.left_inv hz)
  have hD : fderiv ℝ g (e x) = (nativeFiberDifferential f x).comp b := by
    have hDS : (mfderiv IE IR g (e x) : D) = fderiv ℝ g (e x) := mfderiv_eq_fderiv
    exact hDS.symm.trans ((mfderiv_comp (e x) hF hE).trans
      (congrArg (fun L : D => L.comp b) hP))
  have hq : q.proj ∈ e.source := hz
  change cotExtChart a q = exactFiberChartTranslate c g (cotExtChart a z)
  rw [nativeFiberTranslate_chart_coordinates a q hq,nativeFiberTranslate_chart_coordinates a z hz]
  change (e x,(nativeFiberReadout z + c • nativeFiberDifferential f x).comp b) =
    (e x,(nativeFiberReadout z).comp b + c • fderiv ℝ g (e x))
  rw [hD]
  refine Prod.ext rfl ?_
  ext u
  rfl

theorem nativeExactFiberTranslate_smooth (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) :
    ContMDiff IC IC ∞ (nativeExactFiberTranslate (E := E) c f) := by
  intro z
  let a : M := z.proj
  let K := cotExtChart (E := E) a
  let k : Phase E → Phase E := exactFiberChartTranslate c (actualFiberChartPotential a f)
  let T : CR → CR := nativeExactFiberTranslate c f
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have hK : ContMDiffAt IC IP ∞ K z := nativeExactFiberTranslate_chart_smooth a hz
  have hbase : (K z).1 = chartAt E a z.proj :=
    congrArg Prod.fst (nativeFiberTranslate_chart_coordinates a z hz)
  have hG : ContDiffAt ℝ ∞ (actualFiberChartPotential a f) (K z).1 := by
    rw [hbase]
    exact actualFiberChartPotential_contDiffAt a hf ((chartAt E a).map_source hz)
  have hM : ContMDiffAt IP IP ∞ k (K z) := (exactFiberChartTranslate_contDiffAt c hG).contMDiffAt
  have hEq : K (T z) = k (K z) := nativeExactFiberTranslate_in_chart c f hf a z hz
  have hTarget : k (K z) ∈ K.target := by
    rw [← hEq]
    exact K.map_source (nativeExactFiberTranslate_chart_source c f a hz)
  have hOpen : IsOpen K.target := by
    change IsOpen (cotExtChart (E := E) a).target
    rw [cotExt_toPartialEquiv]
    exact (cotChart (E := E) a).open_target
  have hI : ContMDiffAt IP IC ∞ K.symm (k (K z)) :=
    ((contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a))
       _ hTarget).contMDiffAt (hOpen.mem_nhds hTarget)
  have hCont : ContMDiffAt IC IC ∞ (K.symm ∘ k ∘ K) z := hI.comp z (hM.comp z hK)
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hGerm : T =ᶠ[𝓝 z] K.symm ∘ k ∘ K := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
    change T u = K.symm (k (K u))
    have he : K (T u) = k (K u) := nativeExactFiberTranslate_in_chart c f hf a u hu
    calc
      T u = K.symm (K (T u)) :=
        (K.left_inv (nativeExactFiberTranslate_chart_source c f a hu)).symm
      _ = K.symm (k (K u)) := congrArg K.symm he
  exact hCont.congr_of_eventuallyEq hGerm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeExactFiberTranslate_left_inv (c : ℝ) (f : M → ℝ) (z : CR) :
    nativeExactFiberTranslate (-c) f (nativeExactFiberTranslate c f z) = z := by
  rcases z with ⟨x,p⟩
  let d : D := nativeFiberDifferential f x
  let b : D := p
  have h : (b + c • d) + (-c) • d = b := by
    have hn : (-c) • d = -(c • d) := neg_smul c d
    calc
      (b + c • d) + (-c) • d = (b + c • d) + -(c • d) :=
        congrArg (fun t : D => (b + c • d) + t) hn
      _ = b := by simp only [add_assoc,add_neg_cancel,add_zero]
  exact congrArg (fun u : D => (⟨x,u⟩ : CR)) h

def nativeExactFiberTranslateDiffeomorph (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) :
    CR ≃ₘ⟮IC,IC⟯ CR where
  toFun := nativeExactFiberTranslate c f
  invFun := nativeExactFiberTranslate (-c) f
  left_inv := nativeExactFiberTranslate_left_inv c f
  right_inv z := by simpa only [neg_neg] using nativeExactFiberTranslate_left_inv (-c) f z
  contMDiff_toFun := nativeExactFiberTranslate_smooth c f hf
  contMDiff_invFun := nativeExactFiberTranslate_smooth (-c) f hf

/-- The literal tautological shift, comparing actual intrinsic
cotangent covectors after the true manifold derivative, with the
positive sign for translation by plus df. -/
theorem nativeExactFiberTranslate_alpha_shift (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (z : CR) :
    (nativeCotangentClockTautological (nativeExactFiberTranslate c f z)).comp
      (mfderiv IC IC (nativeExactFiberTranslate c f) z) =
      nativeCotangentClockTautological z +
        c • ((nativeFiberDifferential (E := E) f z.proj).comp
          (mfderiv IC IE (fun u : CR => u.proj) z : Phase E →L[ℝ] E)) := by
  let T : CR → CR := nativeExactFiberTranslate c f
  let pr := fun u : CR => u.proj
  have hpr : ContMDiff IC IE ∞ pr := Bundle.contMDiff_proj (fun x : M => CotFiber (E := E) x)
  have hT : MDifferentiableAt IC IC T z :=
    ((nativeExactFiberTranslate_smooth c f hf) z).mdifferentiableAt (by simp)
  have hprd : MDifferentiableAt IC IE pr (T z) := (hpr (T z)).mdifferentiableAt (by simp)
  have hTD := mfderiv_comp z hprd hT
  have hEq : pr ∘ T = pr := rfl
  have hProj : (mfderiv IC IE pr (T z)).comp (mfderiv IC IC T z) = mfderiv IC IE pr z :=
    hTD.symm.trans (mfderiv_congr hEq)
  ext v
  have hV : mfderiv IC IE pr (T z) (mfderiv IC IC T z v) = mfderiv IC IE pr z v :=
    congrArg (fun L : Phase E →L[ℝ] E => L v) hProj
  change (nativeFiberReadout z + c • nativeFiberDifferential (E := E) f z.proj)
      (mfderiv IC IE pr (T z) (mfderiv IC IC T z v)) =
    nativeFiberReadout z (mfderiv IC IE pr z v) + c • (nativeFiberDifferential (E := E) f z.proj (mfderiv IC IE pr z v))
  exact (congrArg (fun x : E =>
    (nativeFiberReadout z + c • nativeFiberDifferential (E := E) f z.proj) x) hV).trans rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Nonzero fiber shift cannot be the literal lift of any smooth base
diffeomorphism: such a lift sends every zero covector to a zero covector.
This distinguishes the new symplectic-preservation result from the
separate historical zero-section argument. -/
theorem nativeExactFiberTranslate_not_lift (c : ℝ) (f : M → ℝ) (hc : c ≠ 0)
    (hdf : ∃ x : M, nativeFiberDifferential (E := E) f x ≠ 0)
    (g : M ≃ₘ⟮IE,IE⟯ M) :
    nativeExactFiberTranslate (E := E) c f ≠
      fun z : CR => (⟨g z.proj,z.snd.comp (mfderiv IE IE g.symm (g z.proj))⟩ : CR) := by
  obtain ⟨x,hx⟩ := hdf
  intro h
  have hQ := congrArg (nativeFiberReadout (E := E) (M := M)) (congrFun h (zeroCot (E := E) x))
  change 0 + c • nativeFiberDifferential f x =
    (0 : D).comp (mfderiv IE IE g.symm (g x)) at hQ
  apply smul_ne_zero hc hx
  simpa only [zero_add,zero_comp] using hQ

#print axioms nativeExactFiberTranslate_in_chart
#print axioms nativeExactFiberTranslate_smooth
#print axioms nativeExactFiberTranslate_left_inv
#print axioms nativeExactFiberTranslateDiffeomorph
#print axioms nativeExactFiberTranslate_alpha_shift
#print axioms nativeExactFiberTranslate_not_lift
end CannasHarness.Smooth.Ch02ActualExactFiberTranslation
