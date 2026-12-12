import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Parametric de Rham calculus on the literal relative time set.
Mixed partials are genuine within derivatives on the product and
coincide at time endpoints by the native boundary symmetry theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Chapter07ActualRelativeTimeDerivative

private theorem bounded_comp_within {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X→Y} {g' : X→L[ℝ]Y} {S : Set X} {x : X}
    (L : Y→L[ℝ]Z) (hg : HasFDerivWithinAt g g' S x) :
    HasFDerivWithinAt (fun p=>L (g p)) (L.comp g') S x := by
  have hL := ContinuousLinearMap.hasFDerivAt (x:=g x) L
  exact HasFDerivAt.comp_hasFDerivWithinAt x hL hg
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "P" => ℝ×E

theorem hasDerivWithinAt_timeSlice {s : Set ℝ} {U : Set E} {A : P→F} {t : ℝ} {x : E}
    (hA : DifferentiableWithinAt ℝ A (s×ˢU) (t,x)) (hx : x∈U) :
    HasDerivWithinAt (fun u=>A (u,x)) (fderivWithin ℝ A (s×ˢU) (t,x) (1,0)) s t := by
  have h := hA.hasFDerivWithinAt.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
    (show MapsTo (fun u : ℝ=>(u,x)) s (s×ˢU) from fun _ hu=>⟨hu,hx⟩)
  exact h.hasDerivWithinAt

theorem fderiv_spaceSlice {s : Set ℝ} {U : Set E} {A : P→F} {t : ℝ} {x : E}
    (hA : DifferentiableWithinAt ℝ A (s×ˢU) (t,x))
    (hU : IsOpen U) (ht : t∈s) (hx : x∈U) :
    fderiv ℝ (fun y=>A (t,y)) x =
      (fderivWithin ℝ A (s×ˢU) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h := hA.hasFDerivWithinAt.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (show MapsTo (fun y : E=>(t,y)) U (s×ˢU) from fun _ hy=>⟨ht,hy⟩)
  exact (h.hasFDerivAt (hU.mem_nhds hx)).fderiv

/-- The literal within derivative in just the time variable is jointly
smooth everywhere on the original relative product. -/
theorem derivWithin_timeSlice_smooth {s : Set ℝ} {U : Set E} {A : P→F}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU)) :
    ContDiffOn ℝ ∞ (fun p : P=>derivWithin (fun t=>A (t,p.2)) s p.1) (s×ˢU) := by
  let T := ContinuousLinearMap.apply ℝ F ((1,0):P)
  have hD := hA.fderivWithin (hs.prod hU.uniqueDiffOn) (by rw [ENat.coe_top_add_one])
  refine (T.contDiff.comp_contDiffOn hD).congr ?_
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hT := hasDerivWithinAt_timeSlice ((hA (t,x) ⟨ht,hx⟩).differentiableWithinAt (by simp)) hx
  exact hT.derivWithin (hs t ht)

variable {k : ℕ}
local notation "A₀" => (E [⋀^Fin k]→L[ℝ]ℝ)
local notation "A₁" => (E [⋀^Fin (k+1)]→L[ℝ]ℝ)

/-- Actual equality of the derivative of the exterior derivative and
the exterior derivative of the derivative. For s=[0,1] this holds also
at times 0 and 1, because the within Hessian is genuinely symmetric. -/
theorem derivWithin_timeSlice_extDeriv_commute {s : Set ℝ} {U : Set E} {A : P→A₀}
    (hs : UniqueDiffOn ℝ s) (hsc : s⊆closure (interior s))
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU))
    {t : ℝ} {x : E} (ht : t∈s) (hx : x∈U) :
    derivWithin (fun a=>extDeriv (fun y=>A (a,y)) x) s t =
      extDeriv (fun y=>derivWithin (fun a=>A (a,y)) s t) x := by
  let D := s×ˢU
  let Z := (P→L[ℝ]A₀)
  let f : P→Z := fderivWithin ℝ A D
  let J := ContinuousLinearMap.inr ℝ ℝ E
  let T : Z→L[ℝ]A₀ := ContinuousLinearMap.apply ℝ A₀ ((1,0):P)
  let Alt := alternatizeUncurryFinCLM (n:=k) ℝ E ℝ
  let B := ((ContinuousLinearMap.compL ℝ E P A₀).flip J)
  let C : Z→L[ℝ]A₁ := Alt.comp B
  let H : P→L[ℝ]Z := fderivWithin ℝ f D (t,x)
  have htD : (t,x)∈D := ⟨ht,hx⟩
  have hD : UniqueDiffOn ℝ D := hs.prod hU.uniqueDiffOn
  have hf : ContDiffOn ℝ ∞ f D := hA.fderivWithin hD (by rw [ENat.coe_top_add_one])
  have hH : HasFDerivWithinAt f H D (t,x) :=
    ((hf (t,x) htD).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hTc := bounded_comp_within (X:=P) (Y:=Z) (Z:=A₀)
    (g:=f) (g':=H) (S:=D) (x:=(t,x)) T hH
  have hCc := bounded_comp_within (X:=P) (Y:=Z) (Z:=A₁)
    (g:=f) (g':=H) (S:=D) (x:=(t,x)) C hH
  have hSymm : IsSymmSndFDerivWithinAt ℝ A D (t,x) := by
    have hReg : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    apply (hA (t,x) htD).isSymmSndFDerivWithinAt hReg hD _ htD
    rw [interior_prod_eq,closure_prod_eq,hU.interior_eq]
    exact ⟨hsc ht,subset_closure hx⟩
  have hTime := hCc.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
    (show MapsTo (fun u : ℝ=>(u,x)) s D from fun _ hu=>⟨hu,hx⟩)
  have hTime' : HasDerivWithinAt (fun u=>C (f (u,x))) (C (H (1,0))) s t :=
    hTime.hasDerivWithinAt
  have hEqTime : (fun u=>extDeriv (fun y=>A (u,y)) x) =ᶠ[𝓝[s] t] (fun u=>C (f (u,x))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    unfold extDeriv
    rw [fderiv_spaceSlice ((hA (u,x) ⟨hu,hx⟩).differentiableWithinAt (by simp)) hU hu hx]
    rfl
  have hTimeFinal := (hTime'.congr_of_eventuallyEq_of_mem hEqTime ht).derivWithin (hs t ht)
  have hSpace := hTc.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (show MapsTo (fun y : E=>(t,y)) U D from fun _ hy=>⟨ht,hy⟩)
  have hFD : HasFDerivAt (fun y=>T (f (t,y))) ((T.comp H).comp J) x :=
    hSpace.hasFDerivAt (hU.mem_nhds hx)
  have hEqSpace : (fun y=>derivWithin (fun u=>A (u,y)) s t) =ᶠ[𝓝 x]
      (fun y=>T (f (t,y))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hY := hasDerivWithinAt_timeSlice ((hA (t,y) ⟨ht,hy⟩).differentiableWithinAt (by simp)) hy
    exact hY.derivWithin (hs t ht)
  rw [hTimeFinal,extDeriv,hEqSpace.fderiv_eq,hFD.fderiv]
  change Alt ((H (1,0)).comp J)=Alt ((T.comp H).comp J)
  apply congrArg Alt
  apply ContinuousLinearMap.ext
  intro v
  exact hSymm.eq (1,0) (J v)

#print axioms hasDerivWithinAt_timeSlice
#print axioms fderiv_spaceSlice
#print axioms derivWithin_timeSlice_smooth
#print axioms derivWithin_timeSlice_extDeriv_commute
end CannasHarness.Chapter07ActualRelativeTimeDerivative
