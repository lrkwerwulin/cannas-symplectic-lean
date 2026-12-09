import CannasHarness.CodexAIGCUnnumbered29GlobalForm
import CannasHarness.CodexAIGCUnnumbered29LocalHamiltonian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smoothness and the Hamiltonian derivative for the actual descended moment. -/
set_option autoImplicit false
noncomputable section
open Set Topology Filter CannasHarness.Smooth
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- The literal descended moment expressed in any vertex atlas chart. -/
theorem ch29OrbitQuotientMoment_inAtlas (c : Ch29VertexChartData v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) (w : Fin n → ℂ)
    (hw : w ∈ (ch29VertexPartialHomeomorph c).target) :
    ch29OrbitQuotientMoment v bounds hs ((ch29VertexPartialHomeomorph c).symm w) =
      ch29SliceMomentPoint v bounds c.face c.basis c.basis_spec w := by
  rw [ch29VertexPartialHomeomorph_target] at hw
  rw [ch29VertexPartialHomeomorph_symm_apply c w hw]
  exact ch29OrbitQuotientMoment_fillClass v bounds c.face c.basis c.basis_spec hs ⟨w,hw⟩

/-- The descended moment is smooth for the verified actual quotient atlas. -/
theorem ch29OrbitQuotientMoment_contMDiff
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    letI := ch29VertexChartedSpace hD hF
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℝ) ∞ (ch29OrbitQuotientMoment v bounds hs) := by
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexIsManifold hD hF
  intro q
  let c := (ch29VertexPartialHomeomorph_cover hD hF q).choose
  let e := ch29VertexPartialHomeomorph c
  have hq : q ∈ e.source := (ch29VertexPartialHomeomorph_cover hD hF q).choose_spec
  have hc : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ e q := by
    have h := contMDiffOn_chart (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞) (x := q)
    exact h.contMDiffAt (e.open_source.mem_nhds hq)
  have h := (ch29SliceMomentPoint_smooth v bounds c.face c.basis c.basis_spec).contMDiff.contMDiffAt.comp q hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hq] with r hr
  change ch29OrbitQuotientMoment v bounds hs r =
    ch29SliceMomentPoint v bounds c.face c.basis c.basis_spec (e r)
  have he := ch29OrbitQuotientMoment_inAtlas c hs (e r) (e.map_source hr)
  rwa [e.left_inv hr] at he

/-- The actual descended moment paired with ξ, differentiated along a
straight coordinate path, equals the pulled-back global symplectic form
contracted with the actual chart generator. -/
theorem ch29OrbitQuotientMoment_chart_Hamiltonian
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (w u : Fin n → ℂ) (hw : w ∈ (ch29VertexPartialHomeomorph c).target) (ξ : Fin n → ℝ) :
    letI := ch29VertexChartedSpace hD hF
    HasDerivAt (fun t : ℝ ↦ ∑ i, ch29OrbitQuotientMoment v bounds hs
        ((ch29VertexPartialHomeomorph c).symm (w + t • u)) i * ξ i)
      ((Form.pullback (E := Fin n → ℂ) (F := Fin n → ℂ) (ch29VertexPartialHomeomorph c).symm
        (ch29VertexGlobalForm hD hF) w) ![ch29ResidualGenerator c.basis ξ w,u]) 0 := by
  letI := ch29VertexChartedSpace hD hF
  rw [ch29VertexGlobalForm_inAtlas hD hF c w hw]
  have he : ∀ᶠ t : ℝ in 𝓝 0, w + t • u ∈ (ch29VertexPartialHomeomorph c).target := by
    have hcont : Continuous (fun t : ℝ ↦ w + t • u) := continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds
      ((ch29VertexPartialHomeomorph c).open_target.mem_nhds (by simpa using hw))
  apply (ch29LocalHamiltonian_hasDerivAt v bounds c.face c.basis c.basis_spec ξ w u).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [ch29OrbitQuotientMoment_inAtlas c hs _ ht]

/-- The derivative is that of the actual residual orbit curve in the actual
vertex chart, not merely a derivative of its proposed monomial model. -/
theorem ch29ActualResidualCurve_chart_derivative
    (c : Ch29VertexChartData v bounds)
    (ht : Function.Surjective (torusProjection v))
    (w : Fin n → ℂ) (hw : w ∈ (ch29VertexPartialHomeomorph c).target) (ξ : Fin n → ℝ) :
    (∀ t : ℝ, ch29ResidualOnClasses v bounds ht (ch28TorusLift (t • ξ))
      ((ch29VertexPartialHomeomorph c).symm w) ∈ (ch29VertexPartialHomeomorph c).source) ∧
    ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦
      ch29VertexPartialHomeomorph c (ch29ResidualOnClasses v bounds ht (ch28TorusLift (t • ξ))
        ((ch29VertexPartialHomeomorph c).symm w)) i)
      (ch29ResidualGenerator c.basis ξ w i) 0 := by
  have hws := hw
  rw [ch29VertexPartialHomeomorph_target] at hws
  let E := ch29VertexPartialHomeomorph c
  let q (t : ℝ) := ch29ResidualOnClasses v bounds ht (ch28TorusLift (t • ξ)) (E.symm w)
  have hIntertwine (t : ℝ) :
      ∃ r : ch29VertexQuotientPatch v bounds c.face,
        r.1 = q t ∧
        (ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec r).1 =
          fun i ↦ (ch29ResidualChartCharacter c.basis (ch28TorusLift (t • ξ)) i : ℂ) * w i := by
    unfold q E
    rw [ch29VertexPartialHomeomorph_symm_apply c w hws]
    exact ch29ResidualChart_intertwines v bounds c.face c.basis c.basis_spec ht
      (ch28TorusLift (t • ξ)) ⟨w,hws⟩
  have hSource (t : ℝ) : q t ∈ E.source := by
    obtain ⟨r,hr,_⟩ := hIntertwine t
    rw [← hr]
    change r.1 ∈ (ch29VertexPartialHomeomorph c).source
    rw [ch29VertexPartialHomeomorph_source]
    exact r.2
  refine ⟨hSource, fun i ↦ ?_⟩
  have he : (fun t : ℝ ↦ E (q t) i) =
      fun t : ℝ ↦ (ch29ResidualChartCharacter c.basis (ch28TorusLift (t • ξ)) i : ℂ) * w i := by
    funext t
    obtain ⟨r,hr,he⟩ := hIntertwine t
    change ch29VertexPartialHomeomorph c (q t) i = _
    rw [← hr, ch29VertexPartialHomeomorph_apply c r.1 r.2]
    exact congrFun he i
  change HasDerivAt (fun t ↦ E (q t) i) _ 0
  rw [he]
  exact ch29ResidualMonomial_hasDerivAt c.basis ξ w i

/-- The same identity evaluated on actual tangent vectors of the global
quotient, transported by the manifold derivative of the inverse chart. -/
theorem ch29OrbitQuotientMoment_eval_globalForm
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (w u : Fin n → ℂ) (hw : w ∈ (ch29VertexPartialHomeomorph c).target) (ξ : Fin n → ℝ) :
    letI := ch29VertexChartedSpace hD hF
    let e := ch29VertexPartialHomeomorph c
    let L := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) e.symm w
    HasDerivAt (fun t : ℝ ↦ ∑ i, ch29OrbitQuotientMoment v bounds hs (e.symm (w + t • u)) i * ξ i)
      (Form.eval₂ (ch29VertexGlobalForm hD hF) (e.symm w)
        (L (ch29ResidualGenerator c.basis ξ w)) (L u)) 0 := by
  letI := ch29VertexChartedSpace hD hF
  dsimp only
  have h := ch29OrbitQuotientMoment_chart_Hamiltonian hD hF c hs w u hw ξ
  let e := ch29VertexPartialHomeomorph c
  let L := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) e.symm w
  let X := ch29ResidualGenerator c.basis ξ w
  have he : (Form.pullback (E := Fin n → ℂ) (F := Fin n → ℂ) e.symm
      (ch29VertexGlobalForm hD hF) w) ![X,u] =
    Form.eval₂ (ch29VertexGlobalForm hD hF) (e.symm w) (L X) (L u) := by
    change (ch29VertexGlobalForm hD hF (e.symm w)) (fun i ↦ L (![X,u] i)) =
      (ch29VertexGlobalForm hD hF (e.symm w)) ![L X,L u]
    have hh : (fun i ↦ L (![X,u] i)) = ![L X,L u] := by
      funext i
      fin_cases i <;> rfl
    rw [hh]
  rw [← he]
  exact h

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_contMDiff
#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_chart_Hamiltonian

#print axioms CannasHarness.Delzant.ch29ActualResidualCurve_chart_derivative

#print axioms CannasHarness.Delzant.ch29OrbitQuotientMoment_eval_globalForm
