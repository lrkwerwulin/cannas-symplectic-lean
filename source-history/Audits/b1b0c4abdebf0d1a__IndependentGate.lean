import CannasHarness.Chapter30ActualTopologicalCircleMomentTube

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
open Ch27NativeCompactFlow

variable {E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- No compactness of the entire ambient manifold and no given flow. -/
theorem raw_genuine_complete_autonomous_flow_from_compact_support
    (V : SmoothVectorField E M) (hK : IsCompact (closure {p | V.atPoint p≠0})) :
    ∃ P : M × ℝ → M, Continuous P ∧ (∀ p, P (p,0)=p) ∧
      ∀ p, IsMIntegralCurve (I:=IE) (fun s => P (p,s)) V.atPoint := by
  obtain ⟨P⟩ := actual_native_support_closure_complete_flow V hK
  exact ⟨P.eval,P.joint,P.zero,P.derivative⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem raw_exact_moment_clock_on_positive_width_band
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (c : ContDiffBump (0:ℝ))
    (hD : ∀ p, (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (V.atPoint p)=c (μ p))
    (δ : ℝ) (hδ : 0<δ) (hδc : 2*δ<c.rIn)
    (p : M) (hp : μ p∈Ioo (-δ) δ) (t : ℝ) (ht : t∈Ioo (-δ) δ) :
    μ (P.eval (p,t))=μ p+t :=
  actual_native_complete_flow_moment_translation V P μ hμ c hD δ hδ hδc p hp t ht

variable {G : Type} {F Z : Type*} [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]

/-- Original action, moment and free zero level only: no given
transverse vector or derivative rank, scalar or ambient flow, inverse,
or choosing a smaller subset of the original moment preimage. -/
theorem raw_actual_circle_free_level_entire_band_homeomorphism
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    ∃ (δ : ℝ) (hδ : 0<δ)
      (e : (Z × Ioo (-δ) δ) ≃ₜ (μ ⁻¹' Ioo (-δ) δ)),
      IsOpen (μ ⁻¹' Ioo (-δ) δ) ∧
      (∀ t : Ioo (-δ) δ, range (fun z : Z => (e (z,t) : M))=μ ⁻¹' {(t:ℝ)}) ∧
      (∀ z, (e (z,⟨0,(show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩)⟩) : M)=i.inclusion z) ∧
      ∀ g z (t : Ioo (-δ) δ), (e (φ.action g z,t) : M)=ψ.action g (e (z,t) : M) := by
  obtain ⟨δ,hδ,e,hO,hμEq,h0,hEq⟩ :=
    actual_original_free_circle_moment_topological_tube ψ φ w μ hμ hProper hInv i hLevel hI hFree hHam
  refine ⟨δ,hδ,e,hO,?_,h0,hEq⟩
  intro t
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact Set.mem_singleton_iff.mpr (hμEq _ _)
  · intro hp
    have heq : μ p=(t:ℝ) := Set.mem_singleton_iff.mp hp
    have hp' : p∈μ ⁻¹' Ioo (-δ) δ := by change μ p∈Ioo (-δ) δ; rw [heq]; exact t.2
    let q := e.symm ⟨p,hp'⟩
    have hq : e q=⟨p,hp'⟩ := e.apply_symm_apply _
    have hqμ := hμEq q.1 q.2
    have hq2 : q.2=t := Subtype.ext (by
      rw [Prod.eta q,hq,heq] at hqμ
      exact hqμ.symm)
    refine ⟨q.1,?_⟩
    change (e (q.1,t):M)=p
    rw [← hq2,Prod.eta q,hq]

#print axioms raw_genuine_complete_autonomous_flow_from_compact_support
#print axioms raw_exact_moment_clock_on_positive_width_band
#print axioms raw_actual_circle_free_level_entire_band_homeomorphism
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
