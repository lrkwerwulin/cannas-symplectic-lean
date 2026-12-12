import CannasHarness.Chapter11HoferCompactMetricSliceAscoli
import CannasHarness.Chapter11HoferNativeSliceLimitTangent
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A uniformly converging sequence of actual tangent lifts of
native C¹ curves is integrable as a true C¹ limit curve on the
interior. Chartwise limits of true derivatives, and the exact
native chart derivative, enforce this compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferNativeAscoli
open Ch11HoferSliceLimit
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- An actual chart of the given manifold and its tangent chart. -/
private def jetCoordinates (p : M) (z : TB) : E×E :=
  (chartAt E p z.proj,(trivializationAt E (TangentSpace IE) p z).2)

private theorem jetCoordinates_continuousOn (p : M) :
    ContinuousOn (jetCoordinates p) {z : TB | z.proj∈(chartAt E p).source} := by
  let c := chartAt E p
  let e := trivializationAt E (TangentSpace IE) p
  let W : Set TB := {z | z.proj∈c.source}
  have hc : Continuous (fun z : TB=>z.proj) := FiberBundle.continuous_proj E (TangentSpace IE)
  have hBase : ContinuousOn (fun z : TB=>c z.proj) W := c.continuousOn.comp hc.continuousOn
    (fun _ hz=>hz)
  have hFiber : ContinuousOn (fun z : TB=>(e z).2) W := e.continuousOn.snd
  exact hBase.prodMk hFiber

private theorem jetCoordinates_snd_eq_native (p : M) (z : TB)
    (hz : z.proj∈(chartAt E p).source) :
    (jetCoordinates p z).2=(show E→L[ℝ]E from mfderiv IE IE (chartAt E p) z.proj) z.2 := by
  change (trivializationAt E (TangentSpace IE) p z).2=
    (show E→L[ℝ]E from mfderiv IE IE (chartAt E p) z.proj) z.2
  have hd := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hz
  rw [TangentBundle.trivializationAt_apply,mfderiv,if_pos hd]
  rfl

private theorem native_jet_coordinate_is_curve_derivative
    (f : ℝ→M) (p : M) (t : ℝ) (hf : MDifferentiableAt IR IE f t)
    (h : f t∈(chartAt E p).source) :
    HasDerivAt ((chartAt E p)∘f) (jetCoordinates p (nativeCurveUnitVelocity (E:=E) f t)).2 t := by
  rw [jetCoordinates_snd_eq_native p _ h]
  let c := chartAt E p
  let D : E→L[ℝ]E := mfderiv IE IE c (f t)
  let V : ℝ→L[ℝ]E := mfderiv IR IE f t
  have hc : HasMFDerivAt IE IE c (f t) D :=
    ((mdifferentiable_chart (I:=IE) p).mdifferentiableAt h).hasMFDerivAt
  have hcD : HasMFDerivAt IR IE (c∘f) t (D.comp V) := hc.comp t hf.hasMFDerivAt
  have hF : HasFDerivAt (c∘f) (D.comp V) t := hcD.hasFDerivAt
  change HasDerivAt (c∘f) (D (V 1)) t
  exact hF.hasDerivAt

variable {B : Type*} [MetricSpace B]

/-- Projection of a genuine total-tangent limit in any compatible
metric model; no theorem is missing between this point and the base. -/
def nativeAscoliBase (b : TB ≃ₜ B) (g : ℝ→B) (t : ℝ) : M :=
  (b.symm (g t)).proj

/-- Reconstruct the C¹ base and certify that its actual native
derivative is precisely the previously extracted bundle curve.
A separate compatible metric homeomorphism keeps the canonical
native tangent topology, with no accidental replacement of instances. -/
theorem actual_native_uniform_tangent_limit_is_C1
    (b : TB ≃ₜ B) (f : ℕ→ℝ→M)
    (hf : ∀ n,ContMDiff IR IE 1 (f n)) (g : ℝ→B) (hg : Continuous g)
    {S U : Set ℝ} (hU : IsOpen U) (hUS : U⊆S) (K : Set B) (hK : IsCompact K)
    (hRange : ∀ n, ∀ t∈S,b (nativeCurveUnitVelocity (E:=E) (f n) t)∈K)
    (hgRange : ∀ t∈S,g t∈K)
    (hLim : TendstoUniformlyOn
      (fun n t=>b (nativeCurveUnitVelocity (E:=E) (f n) t)) g atTop S) :
    ContMDiffOn IR IE 1 (nativeAscoliBase b g) U ∧
      ∀ t∈U,nativeCurveUnitVelocity (E:=E) (nativeAscoliBase b g) t=b.symm (g t) := by
  let G := nativeAscoliBase b g
  let v : ℕ→ℝ→B := fun n t=>b (nativeCurveUnitVelocity (E:=E) (f n) t)
  have hProj : Continuous (fun z : TB=>z.proj) :=
    FiberBundle.continuous_proj E (TangentSpace IE)
  have hl (t : ℝ) (ht : t∈U) : ContMDiffAt IR IE 1 G t ∧
      nativeCurveUnitVelocity (E:=E) G t=b.symm (g t) := by
    let p := G t
    let c := chartAt E p
    let W : Set B := {y | (b.symm y).proj∈c.source}
    let co : B→E×E := jetCoordinates p∘b.symm
    have hW : IsOpen W := c.open_source.preimage (hProj.comp b.symm.continuous)
    have htW : g t∈W := mem_chart_source E p
    have hco : ContinuousOn co W := (jetCoordinates_continuousOn p).comp b.symm.continuous.continuousOn
      (fun _ h=>h)
    obtain ⟨J,hJ,htJ,_hJU,hgW,hFW,hcoLim⟩ :=
      actual_uniform_compose_near_compact_chart v g hg hUS hU hLim K hK
        hRange hgRange hW co hco t ht htW
    let V : ℝ→E := fun x=>(co (g x)).2
    let Wn : ℕ→ℝ→E := fun n x=>(co (v n x)).2
    have huVel : TendstoUniformlyOn Wn V atTop J := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcoLim ε hε] with n hn x hx
      have hLe : dist (V x) (Wn n x)≤dist (co (g x)) (co (v n x)) := by
        rw [dist_eq_norm,dist_eq_norm]
        exact norm_snd_le (co (g x)-co (v n x))
      exact hLe.trans_lt (hn x hx)
    have huPos (x : ℝ) (hx : x∈J) :
        Tendsto (fun n=>c (f n x)) atTop (𝓝 (c (G x))) := by
      have h := continuous_fst.continuousAt.tendsto.comp (hcoLim.tendsto_at hx)
      change Tendsto (fun n=>(jetCoordinates p (b.symm (b
        (nativeCurveUnitVelocity (E:=E) (f n) x)))).1) atTop (𝓝 (c (G x))) at h
      simpa only [b.symm_apply_apply,jetCoordinates,nativeCurveUnitVelocity] using h
    have huDer : ∀ᶠ n in atTop, ∀ x∈J,HasDerivAt (c∘f n) (Wn n x) x := by
      filter_upwards [hFW] with n hn x hx
      have he : f n x∈c.source := by
        have h : v n x∈W := hn x hx
        change (b.symm (b (nativeCurveUnitVelocity (E:=E) (f n) x))).proj∈c.source at h
        simpa only [b.symm_apply_apply,nativeCurveUnitVelocity] using h
      have h := native_jet_coordinate_is_curve_derivative (f n) p x
        ((hf n).mdifferentiableAt (by simp)) he
      simpa only [Wn,co,v,comp_apply,b.symm_apply_apply] using h
    have hD (x : ℝ) (hx : x∈J) : HasDerivAt (c∘G) (V x) x :=
      hasDerivAt_of_tendstoUniformlyOn hJ huVel huDer huPos hx
    have hVelCont : ContinuousOn V J := (hco.comp hg.continuousOn hgW).snd
    have hScalar : ContDiffOn ℝ 1 (c∘G) J := by
      apply (contDiffOn_one_iff_derivWithin hJ.uniqueDiffOn).mpr
      refine ⟨fun x hx=>(hD x hx).differentiableAt.differentiableWithinAt,?_⟩
      apply hVelCont.congr
      intro x hx
      exact (hD x hx).hasDerivWithinAt.derivWithin (hJ.uniqueDiffOn x hx)
    have hc : ContMDiffOn IE IE 1 c.symm c.target :=
      contMDiffOn_chart_symm
    have hp (x : ℝ) (hx : x∈J) : G x∈c.source := hgW x hx
    have hLoc : ContMDiffOn IR IE 1 G J :=
      (hc.comp hScalar.contMDiffOn (fun x hx=>c.map_source (hp x hx))).congr
        (fun x hx=>(c.left_inv (hp x hx)).symm)
    have hAt := (hLoc t htJ).contMDiffAt (hJ.mem_nhds htJ)
    refine ⟨hAt,?_⟩
    let z : TB := b.symm (g t)
    let w := nativeCurveUnitVelocity (E:=E) G t
    have hNative := native_jet_coordinate_is_curve_derivative G p t
      (hAt.mdifferentiableAt (by simp)) (hp t htJ)
    have hTwo : (jetCoordinates p w).2=(jetCoordinates p z).2 :=
      hNative.unique (hD t htJ)
    have hwd : w.proj∈c.source := hp t htJ
    have hzd : z.proj∈c.source := hp t htJ
    rw [jetCoordinates_snd_eq_native p w hwd,jetCoordinates_snd_eq_native p z hzd] at hTwo
    let D : E→L[ℝ]E := mfderiv IE IE c (G t)
    let Di : E→L[ℝ]E := mfderiv IE IE c.symm (c (G t))
    have hInv : Di.comp D=ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I:=IE) p).symm_comp_deriv (hp t htJ)
    have hInj : Injective D := by
      intro a b he
      have h1 := congrArg (fun L : E→L[ℝ]E=>L a) hInv
      have h2 := congrArg (fun L : E→L[ℝ]E=>L b) hInv
      exact h1.symm.trans ((congrArg Di he).trans h2)
    have hFiber : (show E from w.2)=(show E from z.2) := hInj hTwo
    exact TotalSpace.ext (show w.proj=z.proj from rfl) (heq_of_eq hFiber)
  exact ⟨fun t ht=>(hl t ht).1.contMDiffWithinAt,fun t ht=>(hl t ht).2⟩

#print axioms actual_native_uniform_tangent_limit_is_C1
end CannasHarness.Smooth.Ch11HoferNativeAscoli
