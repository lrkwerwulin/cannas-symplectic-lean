import CannasHarness.Chapter06AlternatingPullbackSmooth
import CannasHarness.Chapter06NativeCartan

/-! All-degree native pullback smoothness and exterior naturality when
BOTH map and target form are only smooth on their actual open domains.
The naturality proof localizes the already checked chart proof; no new
original numbered credit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06LocalFormTransport
open Ch06AlternatingPullbackSmooth
variable {D E F M N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
variable {k : ℕ}
local notation "IE" => 𝓘(ℝ,E)
/-- Point-local genuine arbitrary-degree pullback differentiability. -/
theorem model_pullback_smoothOn (f : D → M) {S : Set D} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,D) IE ∞ f S) (A : Form E M k) {U : Set M} (hU : IsOpen U)
    (hA : Form.IsSmoothOn A U) (hImage : MapsTo f S U) :
    ContDiffOn ℝ ∞ (show D → D [⋀^Fin k]→L[ℝ] ℝ from Form.pullback f A) S := by
  intro x hx
  let c := chartAt E (f x)
  let l : D → E := c ∘ f
  let a := Form.inChart A (f x)
  have hcSource : f x ∈ c.source := mem_chart_source E (f x)
  have hcTarget : c (f x) ∈ c.target := c.map_source hcSource
  have hfAt (y : D) (hy : y∈S) := (hf y hy).contMDiffAt (hS.mem_nhds hy)
  have hcAt (q : M) (hq : q∈c.source) : ContMDiffAt IE IE ∞ c q :=
    (contMDiffOn_chart (I := IE) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hciAt (z : E) (hz : z∈c.target) : ContMDiffAt IE IE ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := IE) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hlMAt (y : D) (hy : y∈S) (hfy : f y∈c.source) :
      ContMDiffAt 𝓘(ℝ,D) IE ∞ l y := (hcAt (f y) hfy).comp y (hfAt y hy)
  have hlAt (y : D) (hy : y∈S) (hfy : f y∈c.source) : ContDiffAt ℝ ∞ l y :=
    (hlMAt y hy hfy).contDiffAt
  have hlx := hlAt x hx hcSource
  have hxu : c.symm (l x)∈U := by
    change c.symm (c (f x))∈U
    rw [c.left_inv hcSource]
    exact hImage hx
  have hax : ContDiffAt ℝ ∞ a (l x) :=
    (hA (f x) _ ⟨hcTarget,hxu⟩).contDiffAt
      ((c.isOpen_inter_preimage_symm hU).mem_nhds ⟨hcTarget,hxu⟩)
  have hLx := hlx.fderiv_right (show ∞+1≤(∞ : ℕ∞ω) by simp)
  have hSmooth := (tensor_pullback_smooth (D := D) (E := E) k).contDiffAt.comp x
    ((hax.comp x hlx).prodMk hLx)
  have hNear : (show D → D [⋀^Fin k]→L[ℝ] ℝ from Form.pullback f A) =ᶠ[𝓝 x]
      (fun y => (a (l y)).compContinuousLinearMap (fderiv ℝ l y)) := by
    have hnS : ∀ᶠ y in 𝓝 x, y∈S := hS.mem_nhds hx
    have hn : ∀ᶠ y in 𝓝 x, y∈S ∧ f y∈c.source :=
      hnS.and ((hfAt x hx).continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hcSource))
    filter_upwards [hn] with y hy
    have hEq : c.symm ∘ l =ᶠ[𝓝 y] f := by
      filter_upwards [(hfAt y hy.1).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy.2)] with z hz
      exact c.left_inv hz
    have hd := hEq.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := IE)
    rw [mfderiv_comp y ((hciAt (l y) (c.map_source hy.2)).mdifferentiableAt (by simp))
      ((hlMAt y hy.1 hy.2).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
    ext vs
    change A (f y) (fun j => mfderiv 𝓘(ℝ,D) IE f y (vs j)) =
      A (c.symm (l y)) (fun j => mfderiv IE IE c.symm (l y) (fderiv ℝ l y (vs j)))
    have hp' : c.symm (l y)=f y := c.left_inv hy.2
    have hv := congrArg (fun L : D →L[ℝ] E => fun j => L (vs j)) hd
    exact (congrArg₂ (fun pt : M => fun ts : Fin k → E => A pt ts) hp' hv).symm
  exact (hSmooth.congr_of_eventuallyEq hNear).contDiffWithinAt


/-- Point-local exterior derivative naturality; no smoothness away from the open patch. -/
theorem exterior_pullback_local (f : M → N) {S : Set M} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f S)
    (A : Form F N k) {T : Set N} (hT : IsOpen T)
    (hA : Form.IsSmoothOn A T) (hImage : MapsTo f S T) (p : M) (hpS : p ∈ S) :
    Form.exteriorDerivative (Form.pullback f A) p =
      (Form.exteriorDerivative A (f p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p) := by
  let c := chartAt E p
  let q := f p
  let e := chartAt F q
  let y := c p
  let u : E → N := f ∘ c.symm
  let l : E → F := e ∘ u
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  have hq : q ∈ e.source := mem_chart_source F q
  have hu0 : u y = q := congrArg f (c.left_inv hp)
  have hk0 : l y = e q := congrArg e hu0
  have hcAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hfAt (x : M) (hx : x ∈ S) := (hf x hx).contMDiffAt (hS.mem_nhds hx)
  have hyS : c.symm y ∈ S := c.left_inv hp ▸ hpS
  have huAt (z : E) (hz : z ∈ c.target) (hzS : c.symm z ∈ S) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u z :=
    (hfAt _ hzS).comp z (hcAt z hz)
  have heAt (z : N) (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e z :=
    (contMDiffOn_chart (I := 𝓘(ℝ,F)) z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have heiAt (w : F) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hkAt (z : E) (hz : z ∈ c.target) (hzS : c.symm z ∈ S) (huz : u z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ l z :=
    (heAt (u z) huz).comp z (huAt z hz hzS)
  have huy : u y ∈ e.source := hu0 ▸ hq
  have hkAt' : ContDiffAt ℝ ∞ l y := (hkAt y hy hyS huy).contDiffAt
  let a := Form.inChart A q
  let ac := Form.inChart (Form.pullback (E := E) (F := F) f A) p
  have hac : ac =ᶠ[𝓝 y] (fun z => (a (l z)).compContinuousLinearMap (fderiv ℝ l z)) := by
    have hnear : ∀ᶠ z in 𝓝 y, (z ∈ c.target ∧ c.symm z ∈ S) ∧ u z ∈ e.source :=
      ((show ∀ᶠ z in 𝓝 y, z ∈ c.target from c.open_target.mem_nhds hy).and
        ((hcAt y hy).continuousAt.preimage_mem_nhds (hS.mem_nhds hyS))).and
        ((huAt y hy hyS).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huy))
    filter_upwards [hnear] with z hz
    have huz : u z ∈ e.source := hz.2
    have hik : e.symm ∘ l =ᶠ[𝓝 z] u := by
      filter_upwards [(huAt z hz.1.1 hz.1.2).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huz)] with w hw
      exact e.left_inv hw
    have hdik := hik.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp z ((heiAt (l z) (e.map_source huz)).mdifferentiableAt (by simp))
      ((hkAt z hz.1.1 hz.1.2 huz).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, mfderiv_comp z ((hfAt _ hz.1.2).mdifferentiableAt (by simp))
        ((hcAt z hz.1.1).mdifferentiableAt (by simp))] at hdik
    apply ContinuousAlternatingMap.ext
    intro v
    change (A (u z))
        (fun i ↦ (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f (c.symm z)) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm z) (v i))) =
      (A (e.symm (l z))) (fun i ↦ (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e.symm (l z)) (fderiv ℝ l z (v i)))
    have hp' : e.symm (l z) = u z := e.left_inv huz
    have hvec := congrArg (fun L : E →L[ℝ] F => fun i ↦ L (v i)) hdik
    exact (congrArg₂ (fun pt : N ↦ fun vs : Fin k → F ↦ A pt vs) hp' hvec).symm
  have haAt : DifferentiableAt ℝ a (l y) := by
    rw [hk0]
    have hqt : e.symm (e q)∈T := by
      rw [e.left_inv hq]
      exact hImage hpS
    exact ((hA q _ ⟨e.map_source hq,hqt⟩).contDiffAt
      ((e.isOpen_inter_preimage_symm hT).mem_nhds ⟨e.map_source hq,hqt⟩)).differentiableAt (by simp)
  have hkAt2 : ContDiffAt ℝ 2 l y := hkAt'.of_le (by change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω); exact WithTop.coe_le_coe.mpr le_top)
  have hnat := extDeriv_pullback haAt hkAt2 (by simp)
  have hcx : extDerivWithin ac c.target y = extDeriv ac y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  have hex : extDerivWithin a e.target (e q) = extDeriv a (e q) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hq))]
  have hfinal : extDerivWithin ac c.target y =
      (extDerivWithin a e.target (e q)).compContinuousLinearMap (fderiv ℝ l y) := by
    rw [hcx, hac.extDeriv_eq, hnat, hk0, hex]
  have hdchart : (fderiv ℝ l y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) =
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p) := by
    have hcSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c p :=
      (contMDiffOn_chart (I := 𝓘(ℝ,E)) p hp).contMDiffAt (c.open_source.mem_nhds hp)
    have hcDiff := hcSmooth.mdifferentiableAt (by simp)
    have hEq : l ∘ c =ᶠ[𝓝 p] (e ∘ f) :=
      Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hp) (fun x hx => by
        change e (f (c.symm (c x))) = e (f x)
        rw [c.left_inv hx])
    have hder := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp (f := (c : M → E)) p ((hkAt y hy hyS huy).mdifferentiableAt (by simp)) hcDiff,
      mfderiv_eq_fderiv] at hder
    have hright := mfderiv_comp (g := (e : N → F)) (f := f) p
      ((heAt q hq).mdifferentiableAt (by simp))
      ((hfAt _ hpS).mdifferentiableAt (by simp))
    exact hder.trans hright
  change (extDerivWithin ac c.target y).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) = _
  rw [hfinal]
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDerivWithin a e.target (e q))
    (fun i => ((fderiv ℝ l y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p)) (v i)) =
    (extDerivWithin a e.target (e q))
      (fun i => ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) (v i))
  exact congrArg (fun L : E →L[ℝ] F => (extDerivWithin a e.target (e q)) (fun i => L (v i))) hdchart






#print axioms model_pullback_smoothOn
#print axioms exterior_pullback_local
end CannasHarness.Smooth.Ch06LocalFormTransport
