import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-! Cannas Lemma 18.11 support. For a pre-existing true (not to be
constructed here) real action with continuous orbits and local joint
continuity near every (0,p), prove joint continuity for all times
without a spatially uniform radius. The inverse short time is used
only at its correct moved point. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Filter Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch18CompleteActionContinuity

/-- Local joint continuity near the zero section and continuity
of every actual orbit imply joint continuity of the entire given
additive action. This result neither constructs a complete flow
nor assumes the space or the support compact. -/
theorem continuous_of_real_action_locally_continuous_at_zero {X : Type*}
    [TopologicalSpace X] (T : ℝ → X → X)
    (hzero : T 0 = id) (hadd : ∀ s t : ℝ, T (s+t) = T s ∘ T t)
    (horbit : ∀ p : X, Continuous (fun t : ℝ => T t p))
    (hlocal : ∀ p : X, ∀ᶠ z in 𝓝 ((0 : ℝ),p),
      ContinuousAt (fun u : ℝ × X => T u.1 u.2) z) :
    Continuous (fun z : ℝ × X => T z.1 z.2) := by
  let G := fun z : ℝ × X => T z.1 z.2
  have hz (p : X) : T 0 p = p := congrFun hzero p
  have hSlice (s : ℝ) (p : X) (h : ContinuousAt G (s,p)) :
      ContinuousAt (T s) p := by
    have hj : ContinuousAt (fun q : X => (s,q)) p :=
      continuousAt_const.prodMk continuousAt_id
    exact Filter.Tendsto.comp (f := fun q : X => (s,q)) (g := G) h hj
  have hfixed (q : X) (t : ℝ) : ContinuousAt (T t) q := by
    let A : Set ℝ := {s | ContinuousAt (T s) q}
    have hshift (t₀ : ℝ) : ∀ᶠ s in 𝓝 (0 : ℝ), t₀+s ∈ A ↔ t₀ ∈ A := by
      let p := T t₀ q
      have hLf : Tendsto (fun s : ℝ => (s,p)) (𝓝 0) (𝓝 (0,p)) :=
        (continuousAt_id.prodMk continuousAt_const)
      have hLr : Tendsto (fun s : ℝ => (-s,T s p)) (𝓝 0) (𝓝 (0,p)) := by
        have hC : ContinuousAt (fun s : ℝ => (-s,T s p)) 0 :=
          continuousAt_id.neg.prodMk (horbit p).continuousAt
        change Tendsto (fun s : ℝ => (-s,T s p)) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ),T 0 p)) at hC
        rw [neg_zero,hz] at hC
        exact hC
      filter_upwards [hLf.eventually (hlocal p),hLr.eventually (hlocal p)] with s hf hr
      have h₁ : ContinuousAt (T s) p := hSlice s p hf
      have h₂ : ContinuousAt (T (-s)) (T s p) := hSlice (-s) (T s p) hr
      have he : T (t₀+s) = T s ∘ T t₀ :=
        (congrArg T (add_comm t₀ s)).trans (hadd s t₀)
      have hpoint : T (t₀+s) q = T s p := congrFun he q
      have hv : T t₀ = T (-s) ∘ T (t₀+s) := by
        have h : -s+(t₀+s) = t₀ := by abel
        exact (congrArg T h).symm.trans (hadd (-s) (t₀+s))
      change ContinuousAt (T (t₀+s)) q ↔ ContinuousAt (T t₀) q
      constructor
      · intro h
        rw [hv]
        exact h₂.comp_of_eq h hpoint
      · intro h
        rw [he]
        exact h₁.comp h
    have hnear (t₀ : ℝ) : ∀ᶠ u in 𝓝 t₀, u ∈ A ↔ t₀ ∈ A := by
      have hT : Tendsto (fun u : ℝ => u-t₀) (𝓝 t₀) (𝓝 0) := by
        have hh : ContinuousAt (fun u : ℝ => u-t₀) t₀ := continuousAt_id.sub continuousAt_const
        change Tendsto (fun u : ℝ => u-t₀) (𝓝 t₀) (𝓝 (t₀-t₀)) at hh
        simpa only [sub_self] using hh
      filter_upwards [hT.eventually (hshift t₀)] with u hu
      have he : t₀+(u-t₀) = u := by abel
      rw [he] at hu
      exact hu
    have ho : IsOpen A := isOpen_iff_mem_nhds.mpr (fun u hu =>
      (hnear u).mono (fun _ h => h.mpr hu))
    have hc : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun u hu =>
      (hnear u).mono (fun _ h hm => hu (h.mp hm))))
    have h0 : (0 : ℝ) ∈ A := by change ContinuousAt (T 0) q; rw [hzero]; exact continuousAt_id
    have hEq : A = univ := (show IsClopen A from ⟨hc,ho⟩).eq_univ ⟨0,h0⟩
    exact (show t ∈ A from hEq.symm ▸ mem_univ t)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,p⟩
  let j : ℝ × X → ℝ × X := fun z => (z.1-t,T t z.2)
  have hj : ContinuousAt j (t,p) :=
    (continuous_fst.continuousAt.sub continuousAt_const).prodMk
      ((hfixed p t).comp continuous_snd.continuousAt)
  have hj₀ : j (t,p) = (0,T t p) := Prod.ext (sub_self t) rfl
  have hG : ContinuousAt G (0,T t p) := (hlocal (T t p)).self_of_nhds
  have hcomp : ContinuousAt (G ∘ j) (t,p) := hG.comp_of_eq hj hj₀
  have hEq : G ∘ j = G := by
    funext z
    change T (z.1-t) (T t z.2) = T z.1 z.2
    exact (congrFun (hadd (z.1-t) t) z.2).symm.trans
      (congrArg (fun u : ℝ => T u z.2) (sub_add_cancel z.1 t))
  rw [hEq] at hcomp
  exact hcomp

end CannasHarness.Smooth.Ch18CompleteActionContinuity
