import CannasHarness.CodexAIGCUnnumbered17HodgeOverlap
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic
import CannasHarness.CodexAIGCUnnumbered02CotangentLift
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace CannasHarness.Smooth.Ch02Cotangent
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] {k : ℕ}
theorem exteriorDerivative_pullback_real (f : M → N) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (A : Form F N k) (hA : A.IsSmooth) (p : M) :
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
  have huAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u z :=
    hf.contMDiffAt.comp z (hcAt z hz)
  have heAt (z : N) (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e z :=
    (contMDiffOn_chart (I := 𝓘(ℝ,F)) z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have heiAt (w : F) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hkAt (z : E) (hz : z ∈ c.target) (huz : u z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ l z :=
    (heAt (u z) huz).comp z (huAt z hz)
  have huy : u y ∈ e.source := hu0 ▸ hq
  have hkAt' : ContDiffAt ℝ ∞ l y := (hkAt y hy huy).contDiffAt
  let a := Form.inChart A q
  let ac := Form.inChart (Form.pullback (E := E) (F := F) f A) p
  have hac : ac =ᶠ[𝓝 y] (fun z => (a (l z)).compContinuousLinearMap (fderiv ℝ l z)) := by
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ c.target ∧ u z ∈ e.source :=
      (show ∀ᶠ z in 𝓝 y, z ∈ c.target from c.open_target.mem_nhds hy).and
        ((huAt y hy).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huy))
    filter_upwards [hnear] with z hz
    have huz : u z ∈ e.source := hz.2
    have hik : e.symm ∘ l =ᶠ[𝓝 z] u := by
      filter_upwards [(huAt z hz.1).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huz)] with w hw
      exact e.left_inv hw
    have hdik := hik.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp z ((heiAt (l z) (e.map_source huz)).mdifferentiableAt (by simp))
      ((hkAt z hz.1 huz).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, mfderiv_comp z (hf.mdifferentiableAt (by simp))
        ((hcAt z hz.1).mdifferentiableAt (by simp))] at hdik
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
    exact ((hA q _ (e.map_source hq)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hq))).differentiableAt (by simp)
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
    rw [mfderiv_comp (f := (c : M → E)) p ((hkAt y hy huy).mdifferentiableAt (by simp)) hcDiff,
      mfderiv_eq_fderiv] at hder
    have hright := mfderiv_comp (g := (e : N → F)) (f := f) p
      ((heAt q hq).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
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




#print axioms exteriorDerivative_pullback_real

theorem cotangentLift_preservesCanonical (f : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,F)⟯ N) :
    cotangentLiftPreservesCanonicalStatement f := by
  letI := cotangent_manifold (E := E) (M := M)
  letI := cotangent_manifold (E := F) (M := N)
  let θ := tautologicalForm (E := F) (M := N)
  let L := cotangentLift f
  have h := cotangentLift_preservesTautological f
  change Form.pullback L θ = _ at h
  unfold cotangentLiftPreservesCanonicalStatement
  funext p
  have he := exteriorDerivative_pullback_real L (cotangentLift_contMDiff f) θ
    tautologicalForm_isSmooth p
  rw [h] at he
  ext u
  exact congrArg (fun A : CotangentModel E [⋀^Fin 2]→L[ℝ] ℝ ↦ -(A u)) he.symm

#print axioms cotangentLift_preservesCanonical

end CannasHarness.Smooth.Ch02Cotangent
