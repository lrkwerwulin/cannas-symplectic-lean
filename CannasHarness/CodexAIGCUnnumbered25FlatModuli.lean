import CannasHarness.CodexAIGCUnnumbered25CurvatureMap
import CannasHarness.CodexAIGCUnnumbered25GaugeAction

/-! §25.4, PDF167 b005: genuine gauge curvature covariance and actual
flat-connection quotient. This does not assert a smooth orbifold. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25Curvature

open Ch25ConnectionAffine
open Ch25GaugeAction

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Naturality of the genuine D-valued exterior derivative follows by the
pinned vector-space pullback theorem on the overlapping open charts. -/
theorem exteriorDerivative_pullback (f : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M)
    (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart A p) (chartAt E p).target)
    (p : M) :
    exteriorDerivative (pullback f A) p =
      (exteriorDerivative A (f p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p) := by
  let c := chartAt E p
  let q := f p
  let e := chartAt E q
  let y := c p
  let u : E → M := f ∘ c.symm
  let k : E → E := e ∘ u
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  have hq : q ∈ e.source := mem_chart_source E q
  have hu0 : u y = q := congrArg f (c.left_inv hp)
  have hk0 : k y = e q := congrArg e hu0
  have hcAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have huAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u z :=
    f.contMDiff.contMDiffAt.comp z (hcAt z hz)
  have heAt (z : M) (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e z :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E)) z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have heiAt (w : E) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hkAt (z : E) (hz : z ∈ c.target) (huz : u z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k z :=
    (heAt (u z) huz).comp z (huAt z hz)
  have huy : u y ∈ e.source := hu0 ▸ hq
  have hkAt' : ContDiffAt ℝ ∞ k y := (hkAt y hy huy).contDiffAt
  let a (w : E) := ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (LieValuedOneForm.inChart A q w)
  let ac (w : E) := ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (LieValuedOneForm.inChart (pullback f A) p w)
  have hac : ac =ᶠ[𝓝 y] (fun z => (a (k z)).compContinuousLinearMap (fderiv ℝ k z)) := by
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ c.target ∧ u z ∈ e.source :=
      (show ∀ᶠ z in 𝓝 y, z ∈ c.target from c.open_target.mem_nhds hy).and
        ((huAt y hy).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huy))
    filter_upwards [hnear] with z hz
    have huz : u z ∈ e.source := hz.2
    have hik : e.symm ∘ k =ᶠ[𝓝 z] u := by
      filter_upwards [(huAt z hz.1).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huz)] with w hw
      exact e.left_inv hw
    have hdik := hik.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp z ((heiAt (k z) (e.map_source huz)).mdifferentiableAt (by simp))
      ((hkAt z hz.1 huz).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp))
        ((hcAt z hz.1).mdifferentiableAt (by simp))] at hdik
    apply ContinuousAlternatingMap.ext
    intro v
    change (A (u z))
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f (c.symm z)) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm z) (v 0))) =
      (A (e.symm (k z))) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (k z)) (fderiv ℝ k z (v 0)))
    rw [show e.symm (k z) = u z from e.left_inv huz]
    exact congrArg (fun L : E →L[ℝ] E => A (u z) (L (v 0))) hdik.symm
  have haAt : DifferentiableAt ℝ a (k y) := by
    rw [hk0]
    have h := (hA q _ (e.map_source hq)).contDiffAt (e.open_target.mem_nhds (e.map_source hq))
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := D) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.differentiableAt).comp (e q) (h.differentiableAt (by simp))
  have hkAt2 : ContDiffAt ℝ 2 k y := hkAt'.of_le (by change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω); exact WithTop.coe_le_coe.mpr le_top)
  have hnat := extDeriv_pullback haAt hkAt2 (by simp)
  have hcx : extDerivWithin ac c.target y = extDeriv ac y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  have hex : extDerivWithin a e.target (e q) = extDeriv a (e q) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hq))]
  have hfinal : extDerivWithin ac c.target y =
      (extDerivWithin a e.target (e q)).compContinuousLinearMap (fderiv ℝ k y) := by
    rw [hcx, hac.extDeriv_eq, hnat, hk0, hex]
  have hdchart : (fderiv ℝ k y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p) := by
    have hcSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c p :=
      (contMDiffOn_chart (I := 𝓘(ℝ,E)) p hp).contMDiffAt (c.open_source.mem_nhds hp)
    have hcDiff := hcSmooth.mdifferentiableAt (by simp)
    have hEq : k ∘ c =ᶠ[𝓝 p] (e ∘ f) :=
      Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hp) (fun x hx => by
        change e (f (c.symm (c x))) = e (f x)
        rw [c.left_inv hx])
    have hder := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp (f := (c : M → E)) p ((hkAt y hy huy).mdifferentiableAt (by simp)) hcDiff,
      mfderiv_eq_fderiv] at hder
    have hright := mfderiv_comp (g := (e : M → E)) (f := (f : M → M)) p
      ((heAt q hq).mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))
    exact hder.trans hright
  change (extDerivWithin ac c.target y).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) = _
  rw [hfinal]
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDerivWithin a e.target (e q))
    (fun i => ((fderiv ℝ k y).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p)) (v i)) =
    (extDerivWithin a e.target (e q))
      (fun i => ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p)) (v i))
  exact congrArg (fun L : E →L[ℝ] E => (extDerivWithin a e.target (e q)) (fun i => L (v i))) hdchart



/-- Gauge-natural curvature follows from the actual D-valued exterior
derivative and equivariant transport of the horizontal projection. -/
theorem curvature_pullback_gauge (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ) (p : M) :
    curvature ψ (pullback f.1 A.1) p =
      (curvature ψ A.1 (f.1 p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p) := by
  unfold curvature
  rw [exteriorDerivative_pullback f.1 A.1 A.2.smooth]
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (fun w => exteriorDerivative A.1 (f.1 p) w)
  funext i
  change df (horizontalProjection ψ (pullback f.1 A.1) p (v i)) =
    horizontalProjection ψ A.1 (f.1 p) (df (v i))
  rw [horizontalProjection_apply, horizontalProjection_apply, df.map_sub]
  congr 1
  exact gauge_derivative_fundamental ψ π f (A.1 (f.1 p) (df (v i))) p

theorem flat_gauge_preserved (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) (A : FlatLevel ψ) :
    curvatureMap ψ (f • A.1) = 0 := by
  funext p
  change curvature ψ (pullback (f⁻¹).1 A.1.1) p = 0
  rw [curvature_pullback_gauge ψ π f⁻¹ A.1 p]
  have h : curvature ψ A.1.1 ((f⁻¹).1 p) = 0 := by
    exact congrArg (fun (beta : LieValuedForm (D := D) (E := E) (M := M) 2) => beta ((f⁻¹).1 p)) A.2
  rw [h]
  rfl

/-- The actual gauge action restricted to the zero-curvature level. -/
instance flatGaugeAction (ψ : SmoothAction D G E M) (π : M → B) :
    MulAction (GaugeTransformations ψ π) (FlatLevel ψ) where
  smul f A := ⟨f • A.1, flat_gauge_preserved ψ π f A⟩
  one_smul A := Subtype.ext (one_smul _ A.1)
  mul_smul f g A := Subtype.ext (mul_smul f g A.1)

/-- The literal zero-curvature level modulo the ordinary gauge group.
No smooth or orbifold structure on this quotient is asserted. -/
abbrev FlatConnectionModuli (ψ : SmoothAction D G E M) (π : M → B) :=
  MulAction.orbitRel.Quotient (GaugeTransformations ψ π) (FlatLevel ψ)

theorem flat_orbit_equivalence_iff (ψ : SmoothAction D G E M) (π : M → B)
    (A B : FlatLevel ψ) :
    MulAction.orbitRel (GaugeTransformations ψ π) (FlatLevel ψ) A B ↔
      ∃ f : GaugeTransformations ψ π, f • B.1 = A.1 := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩

#print axioms exteriorDerivative_pullback
#print axioms curvature_pullback_gauge
#print axioms flat_gauge_preserved
#print axioms flatGaugeAction
#print axioms FlatConnectionModuli
#print axioms flat_orbit_equivalence_iff

end CannasHarness.Smooth.Ch25Curvature
