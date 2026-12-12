import CannasHarness.Chapter05IterateDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05TripleCriticalDictionary
open Ch05IterateDifferential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

/-- True criticality on the actual product manifold is equivalent to
vanishing of both original partial covectors. -/
theorem critical_pair_iff (g : M×M→ℝ) (hg : ContMDiff 𝓘(ℝ,E×E) IR ∞ g) (x y : M) :
    mfderiv 𝓘(ℝ,E×E) IR g (x,y)=0 ↔
      partialX (E:=E) g x y=0 ∧ partialY (E:=E) g x y=0 := by
  have hg' : ContMDiff ((IE).prod IE) IR ∞ g := by
    rwa [modelWithCornersSelf_prod] at hg
  have hd:=hg'.contMDiffAt (x:=(x,y)) |>.mdifferentiableAt (by simp)
  let D : (E×E)→L[ℝ]ℝ:=mfderiv ((IE).prod IE) IR g (x,y)
  have hD : (show (E×E)→L[ℝ]ℝ from mfderiv 𝓘(ℝ,E×E) IR g (x,y))=D := by
    rw [modelWithCornersSelf_prod]
  have hl : HasMFDerivAt IE ((IE).prod IE) (fun t:M => (t,y)) x
      (ContinuousLinearMap.inl ℝ E E) := by
    apply ((hasMFDerivAt_id (I:=IE) x).prodMk
      (hasMFDerivAt_const (I:=IE) (I':=IE) y x)).congr_mfderiv
    ext v <;> rfl
  have hr : HasMFDerivAt IE ((IE).prod IE) (fun t:M => (x,t)) y
      (ContinuousLinearMap.inr ℝ E E) := by
    apply ((hasMFDerivAt_const (I:=IE) (I':=IE) x y).prodMk
      (hasMFDerivAt_id (I:=IE) y)).congr_mfderiv
    ext v <;> rfl
  have hX : D.comp (ContinuousLinearMap.inl ℝ E E)=(show E→L[ℝ]ℝ from partialX (E:=E) g x y) :=
    (hd.hasMFDerivAt.comp x (f:=fun t:M => (t,y)) hl).mfderiv.symm
  have hY : D.comp (ContinuousLinearMap.inr ℝ E E)=(show E→L[ℝ]ℝ from partialY (E:=E) g x y) :=
    (hd.hasMFDerivAt.comp y (f:=fun t:M => (x,t)) hr).mfderiv.symm
  constructor
  · intro hc
    have hzero : D=0:=hD.symm.trans hc
    constructor
    · exact hX.symm.trans (by rw [hzero,ContinuousLinearMap.zero_comp])
    · exact hY.symm.trans (by rw [hzero,ContinuousLinearMap.zero_comp])
  · rintro ⟨hx,hy⟩
    have hzero : D=0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hXv:=congrArg (fun A:E→L[ℝ]ℝ => A v.1) (hX.trans hx)
      have hYv:=congrArg (fun A:E→L[ℝ]ℝ => A v.2) (hY.trans hy)
      change D (v.1,0)=0 at hXv
      change D (0,v.2)=0 at hYv
      change D v=0
      calc
        D v=D ((v.1,0)+(0,v.2)) := by rw [Prod.mk_add_mk,add_zero,zero_add]
        _=D (v.1,0)+D (0,v.2) := D.map_add _ _
        _=0 := by rw [hXv,hYv,add_zero]
    exact hD.trans hzero

/-- Exact native two-variable stationarity of the ORIGINAL three-edge
middle action, with both original signed covector balance laws. -/
theorem triple_middle_critical_iff (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (x y z u : M) :
    mfderiv 𝓘(ℝ,E×E) IR (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (z,u)=0 ↔
      (show E→L[ℝ]ℝ from partialY (E:=E) f x z)+(show E→L[ℝ]ℝ from partialX (E:=E) f z u)=0 ∧
      (show E→L[ℝ]ℝ from partialY (E:=E) f z u)+(show E→L[ℝ]ℝ from partialX (E:=E) f u y)=0 := by
  let g : M×M→ℝ:=fun w => f (x,w.1)+f (w.1,w.2)+f (w.2,y)
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hg : ContMDiff 𝓘(ℝ,E×E) IR ∞ g := by
    rw [modelWithCornersSelf_prod]
    exact ((hf'.comp (contMDiff_const.prodMk contMDiff_fst)).add hf').add
      (hf'.comp (contMDiff_snd.prodMk contMDiff_const))
  have h1 : ContMDiff IE IR ∞ (fun t:M => f (x,t)) := (slices_smooth f hf x y).2
  have h2 : ContMDiff IE IR ∞ (fun t:M => f (t,u)) := (slices_smooth f hf x u).1
  have h3 : ContMDiff IE IR ∞ (fun t:M => f (z,t)) := (slices_smooth f hf z y).2
  have h4 : ContMDiff IE IR ∞ (fun t:M => f (t,y)) := (slices_smooth f hf z y).1
  have hX : (show E→L[ℝ]ℝ from partialX (E:=E) g z u)=
      (show E→L[ℝ]ℝ from partialY (E:=E) f x z)+(show E→L[ℝ]ℝ from partialX (E:=E) f z u) := by
    have h := ((h1.contMDiffAt (x:=z) |>.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (h2.contMDiffAt (x:=z) |>.mdifferentiableAt (by simp)).hasMFDerivAt).add
      (hasMFDerivAt_const (I:=IE) (I':=IR) (f (u,y)) z)
    apply h.congr_mfderiv ?_ |>.mfderiv
    exact add_zero _
  have hY : (show E→L[ℝ]ℝ from partialY (E:=E) g z u)=
      (show E→L[ℝ]ℝ from partialY (E:=E) f z u)+(show E→L[ℝ]ℝ from partialX (E:=E) f u y) := by
    have h := ((hasMFDerivAt_const (I:=IE) (I':=IR) (f (x,z)) u).add
      (h3.contMDiffAt (x:=u) |>.mdifferentiableAt (by simp)).hasMFDerivAt).add
      (h4.contMDiffAt (x:=u) |>.mdifferentiableAt (by simp)).hasMFDerivAt
    apply h.congr_mfderiv ?_ |>.mfderiv
    exact congrArg (fun A:E→L[ℝ]ℝ => A+(show E→L[ℝ]ℝ from partialX (E:=E) f u y)) (zero_add _)
  change mfderiv 𝓘(ℝ,E×E) IR g (z,u)=0 ↔ _
  rw [critical_pair_iff g hg z u]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hX.symm.trans hx,hY.symm.trans hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hX.trans hx,hY.trans hy⟩

#print axioms critical_pair_iff
#print axioms triple_middle_critical_iff
end CannasHarness.Smooth.Ch05TripleCriticalDictionary
