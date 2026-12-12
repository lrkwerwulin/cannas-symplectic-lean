import CannasHarness.Chapter07ActualRelativeTimeDerivative

/-! Full model spatial/time derivative commutation for Banach-valued
relative-time families (not only the alternatized de Rham derivative).
This is used to propagate boundary-time flatness to the whole derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualRelativePartialCalculus
open Chapter07ActualRelativeTimeDerivative

private theorem bounded_comp_within {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X→Y} {g' : X→L[ℝ]Y} {S : Set X} {x : X}
    (L : Y→L[ℝ]Z) (hg : HasFDerivWithinAt g g' S x) :
    HasFDerivWithinAt (fun p=>L (g p)) (L.comp g') S x := by
  have hL := ContinuousLinearMap.hasFDerivAt (x:=g x) L
  exact HasFDerivAt.comp_hasFDerivWithinAt x hL hg

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E

def actualRelativeTimePartial (s : Set ℝ) (A : P→V) : P→V :=
  fun z=>derivWithin (fun t=>A (t,z.2)) s z.1

def actualRelativeSpacePartial (A : P→V) : P→(E→L[ℝ]V) :=
  fun z=>fderiv ℝ (fun y=>A (z.1,y)) z.2

theorem actualRelativeTimePartial_smooth {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU)) :
    ContDiffOn ℝ ∞ (actualRelativeTimePartial s A) (s×ˢU) :=
  derivWithin_timeSlice_smooth hs hU hA

theorem actualRelativeSpacePartial_smooth {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU)) :
    ContDiffOn ℝ ∞ (actualRelativeSpacePartial A) (s×ˢU) := by
  let J := ContinuousLinearMap.inr ℝ ℝ E
  let B := (ContinuousLinearMap.compL ℝ E P V).flip J
  have hD := hA.fderivWithin (hs.prod hU.uniqueDiffOn) (by rw [ENat.coe_top_add_one])
  refine (B.contDiff.comp_contDiffOn hD).congr ?_
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  exact fderiv_spaceSlice ((hA (t,x) ⟨ht,hx⟩).differentiableWithinAt (by simp)) hU ht hx

/-- The full within derivative decomposes into the actual temporal and
spatial partials, in the genuine product tangent directions. -/
theorem actualRelativeFullDerivative_decompose {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) {t : ℝ} {x : E}
    (hA : DifferentiableWithinAt ℝ A (s×ˢU) (t,x)) (ht : t∈s) (hx : x∈U) (v : P) :
    fderivWithin ℝ A (s×ˢU) (t,x) v =
      v.1 • actualRelativeTimePartial s A (t,x) + actualRelativeSpacePartial A (t,x) v.2 := by
  let D := fderivWithin ℝ A (s×ˢU) (t,x)
  have htD : actualRelativeTimePartial s A (t,x)=D (1,0) :=
    (hasDerivWithinAt_timeSlice hA hx).derivWithin (hs t ht)
  have hxD : actualRelativeSpacePartial A (t,x) v.2=D (0,v.2) := by
    change fderiv ℝ (fun y=>A (t,y)) x v.2=fderivWithin ℝ A (s×ˢU) (t,x) (0,v.2)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using
      congrArg (fun L : E→L[ℝ]V=>L v.2) (fderiv_spaceSlice hA hU ht hx)
  have ht' : v=v.1 • ((1,0):P)+(0,v.2) := by
    ext <;> simp
  change D v=_
  rw [htD,hxD]
  conv_lhs => rw [ht']
  rw [map_add,map_smul]

/-- Full actual mixed partials commute on the literal relative domain,
at a boundary parameter as well as in the interior. -/
theorem actualRelativeTimeSpacePartial_commute {s : Set ℝ} {U : Set E} {A : P→V}
    (hs : UniqueDiffOn ℝ s) (hsc : s⊆closure (interior s))
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A (s×ˢU))
    {t : ℝ} {x : E} (ht : t∈s) (hx : x∈U) :
    actualRelativeTimePartial s (actualRelativeSpacePartial A) (t,x) =
      actualRelativeSpacePartial (actualRelativeTimePartial s A) (t,x) := by
  let D := s×ˢU
  let Z := (P→L[ℝ]V)
  let f : P→Z := fderivWithin ℝ A D
  let J := ContinuousLinearMap.inr ℝ ℝ E
  let T : Z→L[ℝ]V := ContinuousLinearMap.apply ℝ V ((1,0):P)
  let C : Z→L[ℝ](E→L[ℝ]V) := (ContinuousLinearMap.compL ℝ E P V).flip J
  let H : P→L[ℝ]Z := fderivWithin ℝ f D (t,x)
  have htD : (t,x)∈D := ⟨ht,hx⟩
  have hD : UniqueDiffOn ℝ D := hs.prod hU.uniqueDiffOn
  have hf : ContDiffOn ℝ ∞ f D := hA.fderivWithin hD (by rw [ENat.coe_top_add_one])
  have hH : HasFDerivWithinAt f H D (t,x) :=
    ((hf (t,x) htD).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hTc := bounded_comp_within (X:=P) (Y:=Z) (Z:=V) (g:=f) (g':=H) (S:=D) (x:=(t,x)) T hH
  have hCc := bounded_comp_within (X:=P) (Y:=Z) (Z:=E→L[ℝ]V) (g:=f) (g':=H) (S:=D) (x:=(t,x)) C hH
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
  have hEqTime : (fun u=>actualRelativeSpacePartial A (u,x)) =ᶠ[𝓝[s] t]
      (fun u=>C (f (u,x))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fderiv_spaceSlice ((hA (u,x) ⟨hu,hx⟩).differentiableWithinAt (by simp)) hU hu hx
  have hTimeFinal := (hTime'.congr_of_eventuallyEq_of_mem hEqTime ht).derivWithin (hs t ht)
  have hSpace := hTc.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (show MapsTo (fun y : E=>(t,y)) U D from fun _ hy=>⟨ht,hy⟩)
  have hFD : HasFDerivAt (fun y=>T (f (t,y))) ((T.comp H).comp J) x :=
    hSpace.hasFDerivAt (hU.mem_nhds hx)
  have hEqSpace : (fun y=>actualRelativeTimePartial s A (t,y)) =ᶠ[𝓝 x]
      (fun y=>T (f (t,y))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hY := hasDerivWithinAt_timeSlice ((hA (t,y) ⟨ht,hy⟩).differentiableWithinAt (by simp)) hy
    exact hY.derivWithin (hs t ht)
  change derivWithin (fun u=>actualRelativeSpacePartial A (u,x)) s t =
    fderiv ℝ (fun y=>actualRelativeTimePartial s A (t,y)) x
  rw [hTimeFinal,hEqSpace.fderiv_eq,hFD.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact hSymm.eq (1,0) (J v)

#print axioms actualRelativeTimePartial_smooth
#print axioms actualRelativeSpacePartial_smooth
#print axioms actualRelativeFullDerivative_decompose
#print axioms actualRelativeTimeSpacePartial_commute
end CannasHarness.Chapter07ActualRelativePartialCalculus
