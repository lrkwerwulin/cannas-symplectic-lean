import CannasHarness.Chapter13LocalSymplecticGaugeSmooth
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Native manifold parameters for the actual symplectic congruence
All smoothness hypotheses concern the original form coefficients, not a
chosen smooth gauge. The invertible-intertwiner neighborhood is constructed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch13ManifoldSymplecticGauge
open Ch13PolarOperatorRoot Ch13FixedPolar Ch13LocalSymplecticGauge
  Ch13LocalSymplecticGaugeSmooth
variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local notation "IE" => 𝓘(ℝ,E)

theorem intertwiner_smooth {s : Set M} {W : M → Op H} (W0 : Op H)
    (hW : ContMDiffOn IE 𝓘(ℝ,Op H) ∞ W s)
    (hSk : ∀ x ∈ s, SkewOp (W x)) (hi : ∀ x ∈ s, Function.Injective (W x)) :
    ContMDiffOn IE 𝓘(ℝ,Op H) ∞ (fun x => intertwiner W0 (W x)) s := by
  let S : Set (Op H) := {T | SkewOp T ∧ Function.Injective T}
  let Phi : Op H → Op H := fun T => intertwiner W0 T
  have hp : ContDiffOn ℝ ∞ Phi S :=
    intertwiner_contDiffOn W0 contDiffOn_id (fun _ h => h.1) (fun _ h => h.2)
  have hm : ContMDiffOn 𝓘(ℝ,Op H) 𝓘(ℝ,Op H) ∞ Phi S := hp.contMDiffOn
  have hmaps : MapsTo W s S := fun x hx => ⟨hSk x hx,hi x hx⟩
  exact hm.comp hW hmaps

theorem gauge_smooth {s : Set M} {W : M → Op H} (W0 : Op H)
    (hW : ContMDiffOn IE 𝓘(ℝ,Op H) ∞ W s)
    (hSk : ∀ x ∈ s, SkewOp (W x)) (hi : ∀ x ∈ s, Function.Injective (W x))
    (hInv : ∀ x ∈ s, (intertwiner W0 (W x)).IsInvertible) :
    ContMDiffOn IE 𝓘(ℝ,Op H) ∞ (fun x => gauge W0 (W x)) s := by
  let S : Set (Op H) := {T | SkewOp T ∧ Function.Injective T ∧ (intertwiner W0 T).IsInvertible}
  let Phi : Op H → Op H := fun T => gauge W0 T
  have hp : ContDiffOn ℝ ∞ Phi S :=
    gauge_contDiffOn W0 contDiffOn_id (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  have hm : ContMDiffOn 𝓘(ℝ,Op H) 𝓘(ℝ,Op H) ∞ Phi S := hp.contMDiffOn
  have hmaps : MapsTo W s S := fun x hx => ⟨hSk x hx,hi x hx,hInv x hx⟩
  exact hm.comp hW hmaps

theorem invertible_neighborhood {s : Set M} {W : M → Op H} {a : M}
    (hs : IsOpen s) (ha : a ∈ s) (hW : ContMDiffOn IE 𝓘(ℝ,Op H) ∞ W s)
    (hSk : ∀ x ∈ s, SkewOp (W x)) (hi : ∀ x ∈ s, Function.Injective (W x)) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ V ⊆ s ∧
      ∀ x ∈ V, (intertwiner (W a) (W x)).IsInvertible := by
  have hT := (intertwiner_smooth (W a) hW hSk hi).contMDiffAt (hs.mem_nhds ha)
  have h0 := intertwiner_self_isInvertible (W a) (hSk a ha) (hi a ha)
  have hn : ∀ᶠ x in 𝓝 a, (intertwiner (W a) (W x)).IsInvertible :=
    hT.continuousAt.eventually (isOpen_invertible.mem_nhds h0)
  obtain ⟨V,hV,hVo,haV⟩ := mem_nhds_iff.mp hn
  exact ⟨V ∩ s,hVo.inter hs,⟨haV,ha⟩,inter_subset_right,fun x hx => hV hx.1⟩

/-- Smoothness of the actual inverse family follows from native invertibility. -/
theorem inverse_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {s : Set M} {R : M → V →L[ℝ] V}
    (hR : ContMDiffOn IE 𝓘(ℝ,V →L[ℝ] V) ∞ R s)
    (hi : ∀ x ∈ s, (R x).IsInvertible) :
    ContMDiffOn IE 𝓘(ℝ,V →L[ℝ] V) ∞ (fun x => (R x).inverse) s := by
  let S : Set (V →L[ℝ] V) := {T | T.IsInvertible}
  have hp : ContDiffOn ℝ ∞ (fun T : V →L[ℝ] V => T.inverse) S := by
    intro T hT
    exact (hT.contDiffAt_map_inverse (n := ∞)).contDiffWithinAt
  have hm : ContMDiffOn 𝓘(ℝ,V →L[ℝ] V) 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun T : V →L[ℝ] V => T.inverse) S := hp.contMDiffOn
  exact hm.comp hR (fun x hx => hi x hx)
end CannasHarness.Smooth.Ch13ManifoldSymplecticGauge
