import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace CannasHarness.NativeRankTwoConvexImage

variable {X : Type*} [TopologicalSpace X]

private theorem coordinate_between {f : X → ℝ} (hf : Continuous f) {L : Set X}
    (hL : IsPreconnected L) {p q : X} (hp : p ∈ L) (hq : q ∈ L)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    ∃ x ∈ L, f x = u*f p+v*f q := by
  have h := (hL.image f hf.continuousOn).ordConnected
  have tp : f p ∈ f '' L := mem_image_of_mem f hp
  have tq : f q ∈ f '' L := mem_image_of_mem f hq
  by_cases hpq : f p ≤ f q
  · have h₁ := mul_nonneg hv (sub_nonneg.mpr hpq)
    have h₂ := mul_nonneg hu (sub_nonneg.mpr hpq)
    have h₃ := congrArg (fun a => a * f p) huv
    have h₄ := congrArg (fun a => a * f q) huv
    exact h.out tp tq (show u*f p+v*f q ∈ Icc (f p) (f q) from ⟨by nlinarith, by nlinarith⟩)
  · have hqp := le_of_not_ge hpq
    have h₁ := mul_nonneg hv (sub_nonneg.mpr hqp)
    have h₂ := mul_nonneg hu (sub_nonneg.mpr hqp)
    have h₃ := congrArg (fun a => a * f p) huv
    have h₄ := congrArg (fun a => a * f q) huv
    exact h.out tq tp (show u*f p+v*f q ∈ Icc (f q) (f p) from ⟨by nlinarith, by nlinarith⟩)

/-- For a continuous map into a real plane, connected scalar level sets
force convexity of the image. Use the fiber of the linear functional normal
to the secant, then use the other scalar coordinate's intermediate value
property on that same fiber. No properness or local model is assumed. -/
theorem convex_range_of_scalar_fibers (F : X → ℝ × ℝ) (hF : Continuous F)
    (h : ∀ a b c : ℝ, IsPreconnected {x : X | a * (F x).1 + b * (F x).2 = c}) :
    Convex ℝ (range F) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ u v hu hv huv
  let A := (F q).2 - (F p).2
  let B := (F p).1 - (F q).1
  let K := A * (F p).1 + B * (F p).2
  let L := {x : X | A * (F x).1 + B * (F x).2 = K}
  have hp : p ∈ L := rfl
  have hq : q ∈ L := by
    change A * (F q).1 + B * (F q).2 = K
    dsimp [A, B, K]
    ring
  have hKq : A * (F q).1 + B * (F q).2 = K := hq
  have hm : A * (u * (F p).1 + v * (F q).1) + B * (u * (F p).2 + v * (F q).2) = K := by
    calc
      _ = u * K + v * (A * (F q).1 + B * (F q).2) := by dsimp [K]; ring
      _ = K := by rw [hKq, ← add_mul, huv, one_mul]
  by_cases hB : B = 0
  · by_cases hA : A = 0
    · have hE : F p = F q := Prod.ext (sub_eq_zero.mp hB) (sub_eq_zero.mp hA).symm
      exact ⟨p, by rw [← hE, ← add_smul, huv, one_smul]⟩
    · obtain ⟨x,hx,he⟩ := coordinate_between (f := fun x => (F x).2)
        hF.snd (h A B K) hp hq u v hu hv huv
      have hxK : A * (F x).1 + B * (F x).2 = K := hx
      have hs : A * (F x).1 = A * (u * (F p).1 + v * (F q).1) := by
        rw [hB, zero_mul, add_zero] at hxK hm
        exact hxK.trans hm.symm
      exact ⟨x, Prod.ext (mul_left_cancel₀ hA hs) he⟩
  · obtain ⟨x,hx,he⟩ := coordinate_between (f := fun x => (F x).1)
      hF.fst (h A B K) hp hq u v hu hv huv
    have hxK : A * (F x).1 + B * (F x).2 = K := hx
    rw [he] at hxK
    have hs := add_left_cancel (hxK.trans hm.symm)
    exact ⟨x, Prod.ext he (mul_left_cancel₀ hB hs)⟩


/-- Dual-valued formulation for a momentum map. Two spanning Lie algebra
vectors suffice. Scalar level-set connectedness is the only geometric input. -/
theorem convex_dual_range_of_scalar_fibers {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : X → Module.Dual ℝ E) (e₁ e₂ : E)
    (hspan : ∀ ξ : E, ∃ a b : ℝ, ξ = a • e₁ + b • e₂)
    (h₁ : Continuous fun x => μ x e₁) (h₂ : Continuous fun x => μ x e₂)
    (hconn : ∀ ξ : E, ∀ c : ℝ, IsPreconnected {x : X | μ x ξ = c}) :
    Convex ℝ (range μ) := by
  let F : X → ℝ × ℝ := fun x => (μ x e₁, μ x e₂)
  have hp : Convex ℝ (range F) := convex_range_of_scalar_fibers F (h₁.prodMk h₂) (by
    intro a b c
    convert hconn (a • e₁ + b • e₂) c using 1
    ext x
    simp [F, map_add, map_smul])
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ u v hu hv huv
  obtain ⟨x,hx⟩ := hp (mem_range_self p) (mem_range_self q) hu hv huv
  have hxe₁ : μ x e₁ = u * μ p e₁ + v * μ q e₁ := congrArg Prod.fst hx
  have hxe₂ : μ x e₂ = u * μ p e₂ + v * μ q e₂ := congrArg Prod.snd hx
  refine ⟨x, LinearMap.ext fun ξ => ?_⟩
  obtain ⟨a,b,rfl⟩ := hspan ξ
  simp [map_add, map_smul, hxe₁, hxe₂]

end CannasHarness.NativeRankTwoConvexImage
