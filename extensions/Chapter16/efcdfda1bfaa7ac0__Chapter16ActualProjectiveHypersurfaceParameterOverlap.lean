import CannasHarness.Chapter16ActualProjectiveHypersurfaceOpenImmersion

/-! The two actual adapted coordinates on one homogeneous zero slice
agree by a genuine holomorphic open overlap change. The transition is
computed from the very same ambient inverses, not a new manifold atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1540000
noncomputable section
open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
@[reducible] local instance instActualHypersurfaceParameterOverlapAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d
local instance instActualHypersurfaceParameterOverlapManifold (d : ℕ) :
    IsManifold 𝓘(ℂ,V d) ω (Q d) := actualOrdinaryProjective_isManifold d

namespace NativeRegularProjectiveZeroWindow

variable {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p q : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p) (B : NativeRegularProjectiveZeroWindow P q)

local notation "H" => 𝓘(ℂ,V n)
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "J" => 𝓘(ℂ,V n × ℂ)

/-- A chart's actual part where its stated inverse window is available. -/
def localParamAmbientZone : Set (Q (n+1)) := A.chart.source ∩ A.chart ⁻¹' A.inverse_window

theorem localParamAmbientZone_open : IsOpen A.localParamAmbientZone :=
  A.chart.isOpen_inter_preimage A.inverse_open

private theorem localParam_mem_ambientZone {x : V n} (hx : x ∈ A.slice) :
    A.localParam x ∈ A.localParamAmbientZone := by
  have h := A.localParam_exact hx
  exact ⟨h.1,by change A.chart (A.localParam x) ∈ A.inverse_window; rw [h.2.1]; exact hx⟩

private theorem localParam_explicit_inverse {z : Q (n+1)}
    (hz : z ∈ A.localParamAmbientZone) (h0 : z ∈ actualHomogeneousProjectiveZero P) :
    (A.chart z).1 ∈ A.slice ∧ A.localParam (A.chart z).1 = z := by
  have h : A.chart z = ((A.chart z).1,(0 : ℂ)) := Prod.ext rfl ((A.zero_iff z hz.1).mp h0)
  constructor
  · change ((A.chart z).1,(0 : ℂ)) ∈ A.inverse_window
    rw [← h]
    exact hz.2
  · change A.chart.symm ((A.chart z).1,(0 : ℂ)) = z
    rw [← h]
    exact A.chart.left_inv hz.1

def localParamOverlap : Set (V n) := A.slice ∩ A.localParam ⁻¹' B.localParamAmbientZone

theorem localParamOverlap_open : IsOpen (A.localParamOverlap B) :=
  A.localParam_analytic.continuousOn.isOpen_inter_preimage A.slice_open B.localParamAmbientZone_open

theorem localParamOverlap_iff_exact_range (x : V n) :
    x ∈ A.localParamOverlap B ↔ x ∈ A.slice ∧ A.localParam x ∈ Set.range B.localParamOnOpens := by
  rw [B.localParamOnOpens_range]
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.1,hx.2.2,(A.localParam_exact hx.1).2.2⟩
  · rintro ⟨hx,h₁,h₂,_⟩
    exact ⟨hx,h₁,h₂⟩

def localParamCoordinateChange : V n → V n := fun x => (B.chart (A.localParam x)).1

theorem localParamCoordinateChange_same_point {x : V n} (hx : x ∈ A.localParamOverlap B) :
    B.localParam (A.localParamCoordinateChange B x) = A.localParam x :=
  (B.localParam_explicit_inverse hx.2 (A.localParam_exact hx.1).2.2).2

theorem localParamCoordinateChange_target {x : V n} (hx : x ∈ A.localParamOverlap B) :
    A.localParamCoordinateChange B x ∈ B.localParamOverlap A := by
  refine ⟨(B.localParam_explicit_inverse hx.2 (A.localParam_exact hx.1).2.2).1,?_⟩
  change B.localParam (A.localParamCoordinateChange B x) ∈ A.localParamAmbientZone
  rw [A.localParamCoordinateChange_same_point B hx]
  exact A.localParam_mem_ambientZone hx.1

theorem localParamCoordinateChange_inverse {x : V n} (hx : x ∈ A.localParamOverlap B) :
    B.localParamCoordinateChange A (A.localParamCoordinateChange B x) = x := by
  change (A.chart (B.localParam (A.localParamCoordinateChange B x))).1 = x
  rw [A.localParamCoordinateChange_same_point B hx, (A.localParam_exact hx.1).2.1]

theorem localParamCoordinateChange_analytic :
    ContDiffOn ℂ ω (A.localParamCoordinateChange B) (A.localParamOverlap B) := by
  have hg : ContMDiffOn H J ω ((B.chart : Q (n+1) → V n × ℂ) ∘ A.localParam)
      (A.localParamOverlap B) :=
    B.forward_analytic.comp (A.localParam_analytic.mono (fun _ hx => hx.1)) (fun _ hx => hx.2.1)
  have hf : ContMDiff J H ω (Prod.fst : V n × ℂ → V n) := contDiff_fst.contMDiff
  exact (hf.comp_contMDiffOn hg).contDiffOn

/-- The overlap is an open partial homeomorphism on the exact model space,
not merely a map between abstract witnesses for two locally equal sets. -/
def localParamBiholomorphicOverlap : OpenPartialHomeomorph (V n) (V n) where
  toPartialEquiv :=
    { toFun := A.localParamCoordinateChange B
      invFun := B.localParamCoordinateChange A
      source := A.localParamOverlap B
      target := B.localParamOverlap A
      map_source' := by intro x hx; exact A.localParamCoordinateChange_target B (x := x) hx
      map_target' := by intro x hx; exact B.localParamCoordinateChange_target A (x := x) hx
      left_inv' := by intro x hx; exact A.localParamCoordinateChange_inverse B (x := x) hx
      right_inv' := by intro x hx; exact B.localParamCoordinateChange_inverse A (x := x) hx }
  open_source := A.localParamOverlap_open B
  open_target := B.localParamOverlap_open A
  continuousOn_toFun := (A.localParamCoordinateChange_analytic B).continuousOn
  continuousOn_invFun := (B.localParamCoordinateChange_analytic A).continuousOn

theorem localParamBiholomorphicOverlap_analytic :
    ContDiffOn ℂ ω (A.localParamBiholomorphicOverlap B : V n → V n)
      (A.localParamBiholomorphicOverlap B).source ∧
    ContDiffOn ℂ ω ((A.localParamBiholomorphicOverlap B).symm : V n → V n)
      (A.localParamBiholomorphicOverlap B).target :=
  ⟨A.localParamCoordinateChange_analytic B,B.localParamCoordinateChange_analytic A⟩

/-- At the same actual zero, the forward and inverse local projections give
the actual other coordinate. Both relative images are required. -/
theorem localParamBiholomorphicOverlap_on_common_zero {z : Q (n+1)}
    (ha : z ∈ Set.range A.localParamOnOpens) (hb : z ∈ Set.range B.localParamOnOpens) :
    (A.chart z).1 ∈ (A.localParamBiholomorphicOverlap B).source ∧
      A.localParamBiholomorphicOverlap B (A.chart z).1 = (B.chart z).1 := by
  have ha' := ha
  rw [A.localParamOnOpens_range] at ha'
  obtain ⟨hs,hz⟩ := A.localParam_explicit_inverse ⟨ha'.1,ha'.2.1⟩ ha'.2.2
  constructor
  · change (A.chart z).1 ∈ A.localParamOverlap B
    refine (A.localParamOverlap_iff_exact_range B (A.chart z).1).2 ⟨hs,?_⟩
    rwa [hz]
  · change (B.chart (A.localParam (A.chart z).1)).1 = (B.chart z).1
    rw [hz]

theorem localParamCoordinateChange_mfderiv_chain {x : V n} (hx : x ∈ A.localParamOverlap B) :
    (mfderiv H I A.localParam x : V n →L[ℂ] V (n+1)) =
      (mfderiv H I B.localParam (A.localParamCoordinateChange B x)).comp
        (fderiv ℂ (A.localParamCoordinateChange B) x) := by
  have hDiff : DifferentiableAt ℂ (A.localParamCoordinateChange B) x :=
    (((A.localParamCoordinateChange_analytic B) x hx).contDiffAt
      ((A.localParamOverlap_open B).mem_nhds hx)).differentiableAt (by simp)
  have hB := (B.localParam_hasMFDerivAt (A.localParamCoordinateChange_target B hx).1).mdifferentiableAt
  have hC := hB.hasMFDerivAt.comp x hDiff.hasFDerivAt.hasMFDerivAt
  have hE : A.localParam =ᶠ[𝓝 x] B.localParam ∘ A.localParamCoordinateChange B :=
    Filter.mem_of_superset ((A.localParamOverlap_open B).mem_nhds hx)
      (fun _ hy => (A.localParamCoordinateChange_same_point B hy).symm)
  exact (hC.congr_of_eventuallyEq hE).mfderiv

theorem localParamBiholomorphicOverlap_native_open_jets {x : V n} (hx : x ∈ A.localParamOverlap B) :
    let u : A.localParamOpens := ⟨x,hx.1⟩
    let v : B.localParamOpens :=
      ⟨A.localParamCoordinateChange B x,(A.localParamCoordinateChange_target B hx).1⟩
    (mfderiv H I A.localParamOnOpens u : V n →L[ℂ] V (n+1)) =
      (mfderiv H I B.localParamOnOpens v).comp
        (fderiv ℂ (A.localParamBiholomorphicOverlap B : V n → V n) x) := by
  dsimp only
  rw [A.localParamOnOpens_mfderiv _,B.localParamOnOpens_mfderiv _]
  exact A.localParamCoordinateChange_mfderiv_chain B hx

#print axioms localParamAmbientZone_open
#print axioms localParamOverlap_open
#print axioms localParamOverlap_iff_exact_range
#print axioms localParamCoordinateChange_same_point
#print axioms localParamCoordinateChange_analytic
#print axioms localParamBiholomorphicOverlap
#print axioms localParamBiholomorphicOverlap_analytic
#print axioms localParamBiholomorphicOverlap_on_common_zero
#print axioms localParamCoordinateChange_mfderiv_chain
#print axioms localParamBiholomorphicOverlap_native_open_jets
end NativeRegularProjectiveZeroWindow
end CannasHarness.Ch16RegularProjectiveHypersurface
