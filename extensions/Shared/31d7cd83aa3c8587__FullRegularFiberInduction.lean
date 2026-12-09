import CannasHarness.ActualRegularPrefixFiberConnected
import CannasHarness.JointRegularLocalOpen
import CannasHarness.RegularFiberDensity
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27FullRegularFiberInduction

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27MomentComponentChartHessian
open Ch27ActualRegularPrefixFiberConnected Ch27JointRegularLocalOpen
open CannasHarness.Topology.Ch27RegularFiberDensity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Continuity bridge for the Cannas Homework 21 regular-value induction.
Density of regular prefix values and connectedness at such prefix values
give connectedness at every nonempty full regular value, even if its prefix
is not regular. The hypotheses do not assert density of connected points
inside a singular fiber. -/
theorem actual_full_regular_fiber_connected_of_dense_prefix {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n),
      let f : M → I → ℝ := fun p i ↦ μ p (Y i)
      let H : M → ℝ := fun p ↦ μ p X
      let F : M → (I → ℝ) × ℝ := fun p ↦ (f p,H p)
      let G : Set (I → ℝ) := {a | ∀ p, f p = a →
        ∃ L : E →L[ℝ] (I → ℝ),
          HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) ∧ Surjective L}
      Dense G → (∀ a ∈ G, IsPreconnected (f ⁻¹' {a})) →
      ∀ z ∈ range F,
        (∀ p, F p = z → ∃ D : E →L[ℝ] ((I → ℝ) × ℝ), Surjective D ∧
          HasFDerivAt (F ∘ (chartAt E p).symm) D (chartAt E p p)) →
        IsConnected (F ⁻¹' {z}) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y
  dsimp only
  intro hG hPrev z hz hreg
  let f : M → I → ℝ := fun p i ↦ μ p (Y i)
  let H : M → ℝ := fun p ↦ μ p X
  let F : M → (I → ℝ) × ℝ := fun p ↦ (f p,H p)
  let G : Set (I → ℝ) := {a | ∀ p, f p = a →
    ∃ L : E →L[ℝ] (I → ℝ),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) ∧ Surjective L}
  have hs (A : TorusVector n) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q A) :=
    (ContinuousLinearMap.apply ℝ ℝ A).contDiff.contMDiff.comp hm.smooth
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, I → ℝ) ∞ f := contMDiff_pi_space.mpr (fun i ↦ hs (Y i))
  have hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, (I → ℝ) × ℝ) ∞ F := hf.prodMk_space (hs X)
  have hGood : ∀ t ∈ G ×ˢ (univ : Set ℝ), IsPreconnected (F ⁻¹' {t}) := by
    rintro ⟨a,b⟩ ⟨ha,_hb⟩
    let S : Set M := {q | ∀ i, μ q (Y i) = a i}
    have hS : S = f ⁻¹' {a} := by
      ext p
      change (∀ i, μ p (Y i) = a i) ↔ f p = a
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    have hc : IsCompact S := hS ▸ (isClosed_singleton.preimage hf.continuous).isCompact
    have hp : IsPreconnected S := hS ▸ hPrev a ha
    let h : S → ℝ := fun q ↦ H q.val
    have heq : F ⁻¹' {(a,b)} = Subtype.val '' (h ⁻¹' {b}) := by
      ext q
      constructor
      · intro hq
        have ht : F q = (a,b) := hq
        refine ⟨⟨q,fun i ↦ congrFun (congrArg Prod.fst ht) i⟩,congrArg Prod.snd ht,rfl⟩
      · rintro ⟨⟨q,hq⟩,hb,rfl⟩
        exact Prod.ext (funext hq) hb
    rw [heq]
    by_cases hn : (h ⁻¹' {b}).Nonempty
    · obtain ⟨q,hq⟩ := hn
      have hConn := actual_regular_prefix_connected_last_fiber n ψ w μ hm hψ X Y a hc hp
        (fun p hp ↦ ha p (funext hp)) b ⟨q,hq⟩
      exact (hConn.image _ continuous_subtype_val.continuousOn).isPreconnected
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, image_empty]
      exact isPreconnected_empty
  apply connected_fiber_of_dense_and_locallyOpen F hF.continuous
    (G ×ˢ (univ : Set ℝ)) (hG.prod dense_univ) hGood z hz
  intro p hp U hU hpU
  obtain ⟨D,hD,dF⟩ := hreg p hp
  have hN := manifold_joint_locally_open F hF p D hD dF U hU hpU
  rwa [hp] at hN

end CannasHarness.Smooth.Ch27FullRegularFiberInduction
