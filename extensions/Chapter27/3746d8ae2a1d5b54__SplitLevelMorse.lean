import CannasHarness.ActualSplitLevel
import CannasHarness.RechartedRestrictedHessian
import CannasHarness.CodexAIGCChapter27SmoothFlatMorse

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch27SplitLevelMorse

open Ch27ActualNormalDescent Ch27JointSmoothLevelNormal Ch27RechartedRestrictedHessian
open CannasHarness.Chapter27PartialKernelProduct Ch27SmoothFlatMorse

universe u
variable {K N : Type u} {W : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One genuine smooth partial-level chart and its actual splittable tangent
kernel give a Morse–Bott quadratic model for the restricted height. Its
quadratic term is exactly the original ambient normal Hessian block. -/
theorem split_regular_level_morse
    (f : K × N → W) (h : K × N → ℝ) (U : Set (K × N)) (crit : K × N → Prop)
    (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (hcrit : ∀ y ∈ U, crit y → fderiv ℝ h y = 0)
    (hd : HasNormalDescent f h) (hc : HasPartialLevelSmoothHessian f h U crit)
    (σ : (tangentKernel (fderiv ℝ f 0) × N) ≃L[ℝ] (fderiv ℝ f 0).ker)
    (hσ : ∀ v, (σ v).val.2 = v.2) :
    let L := fderiv ℝ f 0
    let T := tangentKernel L
    ∃ (e : OpenPartialHomeomorph (K × N) (K × N))
      (m : OpenPartialHomeomorph (T × N) (T × N)),
      e.source ⊆ U ∧ (0 : K × N) ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, f y = f 0 ↔ e y ∈ L.ker) ∧
      (∀ x ∈ m.source, (σ x).val ∈ e.target) ∧
      (0 : T × N) ∈ m.source ∧ m 0 = 0 ∧
      ContDiffOn ℝ ∞ m m.source ∧ ContDiffOn ℝ ∞ m.symm m.target ∧
      ∀ x ∈ m.source, let y := e.symm (σ x).val
        y ∈ e.source ∧ f y = f 0 ∧ (m x).1 = x.1 ∧
        h y - h 0 = (1 / 2 : ℝ) *
          fderiv ℝ (fderiv ℝ h) 0 (0,(m x).2) (0,(m x).2) := by
  let L := fderiv ℝ f 0
  let T := tangentKernel L
  let j : (T × N) →L[ℝ] (K × N) := L.ker.subtypeL.comp σ.toContinuousLinearMap
  have hj (u : T × N) : j u = (σ u).val := rfl
  have hjN (u : T × N) : (j u).2 = u.2 := hσ u
  obtain ⟨e,hes,he,he0,hfe,hie,_,hl,hhess⟩ := hc
  let S := j ⁻¹' e.target
  have hSo : IsOpen S := e.open_target.preimage j.continuous
  have ht : (0 : K × N) ∈ e.target := he0 ▸ e.map_source he
  have hS0 : (0 : T × N) ∈ S := by
    change j 0 ∈ e.target
    rw [map_zero]
    exact ht
  let ψ : T × N → K × N := e.symm ∘ j
  let g : T × N → ℝ := h ∘ ψ
  let H : K × N → ℝ := h ∘ e.symm
  have hψ : ContDiffOn ℝ ∞ ψ S :=
    hie.comp j.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hψU : MapsTo ψ S U := fun _ hx ↦ hes (e.map_target hx)
  have hg : ContDiffOn ℝ ∞ g S := hh.comp hψ hψU
  have hflat (b : T) (hb : (b,(0 : N)) ∈ S) : fderiv ℝ g (b,0) = 0 := by
    let x : T × N := (b,0)
    have hy : ψ x ∈ e.source := e.map_target hb
    have hcritY : crit (ψ x) := by
      apply ((hl _ hy).2.2).mp
      change (e (e.symm (j x))).2 = 0
      rw [e.right_inv hb, hjN]
    have hhy : DifferentiableAt ℝ h (ψ x) :=
      (hh.contDiffAt (hU.mem_nhds (hψU hb))).differentiableAt (by simp)
    have hpx : DifferentiableAt ℝ ψ x :=
      (hψ.contDiffAt (hSo.mem_nhds hb)).differentiableAt (by simp)
    change fderiv ℝ (h ∘ ψ) x = 0
    rw [fderiv_comp x hhy hpx, hcrit _ (hes hy) hcritY, ContinuousLinearMap.zero_comp]
  have hHs : ContDiffAt ℝ ∞ H (0 : K × N) := by
    exact (hh.contDiffAt (hU.mem_nhds (hes (e.map_target ht)))).comp 0
      (hie.contDiffAt (e.open_target.mem_nhds ht))
  have hH2 : ContDiffAt ℝ 2 H (0 : K × N) :=
    hHs.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨_,⟨B,hB,_⟩,hbest⟩ := hd
  have hBs := hbest B hB
  have hessian (u v : T × N) : fderiv ℝ (fderiv ℝ g) 0 u v = B u.2 v.2 := by
    change fderiv ℝ (fderiv ℝ (H ∘ j)) 0 u v = _
    rw [hessian_linear_restriction H j hH2, hhess, hj, hj]
    rw [← hB (σ u) (σ v), hσ, hσ]
  have hnondeg (u : N)
      (hu : ∀ v : N, fderiv ℝ (fderiv ℝ g) 0 (0,u) (0,v) = 0) : u = 0 := by
    apply hBs.2.2
    apply ContinuousLinearMap.ext
    intro v
    rw [map_zero]
    exact (hessian (0,u) (0,v)).symm.trans (hu v)
  obtain ⟨m,hm0,hm00,hmS,hm,hmI,_,hmG⟩ :=
    smooth_flat_morse_lemma g S hSo hS0 hg hflat hnondeg
  refine ⟨e,m,hes,he,he0,hfe,hie,fun y hy ↦ (hl y hy).1,fun x hx ↦ hmS hx,hm0,hm00,hm,hmI,?_⟩
  intro x hx
  have hxt : j x ∈ e.target := hmS hx
  have hy : ψ x ∈ e.source := e.map_target hxt
  have hyf : f (ψ x) = f 0 := by
    apply ((hl _ hy).1).2
    change e (e.symm (j x)) ∈ L.ker
    rw [e.right_inv hxt, hj]
    exact (σ x).property
  refine ⟨hy,hyf,(hmG x hx).1,?_⟩
  have hg0 : g 0 = h 0 := by
    change h (e.symm (j 0)) = h 0
    rw [map_zero, (congrArg e.symm he0).symm.trans (e.left_inv he)]
  change g x - h 0 = _
  rw [← hg0, (hmG x hx).2, hessian]
  rw [hBs.1]

end CannasHarness.Smooth.Ch27SplitLevelMorse
