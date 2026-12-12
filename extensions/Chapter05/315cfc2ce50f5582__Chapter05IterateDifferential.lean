import CannasHarness.Chapter05NativeCriticalSelector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05IterateDifferential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

/-- Smooth original one-slot restrictions, with the other point fixed. -/
theorem slices_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (x y : M) :
    ContMDiff IE IR ∞ (fun w : M => f (w,y)) ∧
      ContMDiff IE IR ∞ (fun w : M => f (x,w)) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  exact ⟨hf'.comp (contMDiff_id.prodMk contMDiff_const),
    hf'.comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- Native two-slot chain rule in the original covectors. -/
theorem pair_derivative (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (a b : M→M) (ha : ContMDiff IE IE ∞ a) (hb : ContMDiff IE IE ∞ b) (p : M) :
    (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (a t,b t)) p)=
      (show E→L[ℝ]ℝ from partialX (E:=E) f (a p) (b p)).comp
        (show E→L[ℝ]E from mfderiv IE IE a p)+
      (show E→L[ℝ]ℝ from partialY (E:=E) f (a p) (b p)).comp
        (show E→L[ℝ]E from mfderiv IE IE b p) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hd := hf'.contMDiffAt (x:=(a p,b p)) |>.mdifferentiableAt (by simp)
  let D : (E×E)→L[ℝ]ℝ := mfderiv ((IE).prod IE) IR f (a p,b p)
  have hl : HasMFDerivAt IE ((IE).prod IE) (fun t : M => (t,b p)) (a p)
      (ContinuousLinearMap.inl ℝ E E) := by
    apply ((hasMFDerivAt_id (I:=IE) (a p)).prodMk
      (hasMFDerivAt_const (I:=IE) (I':=IE) (b p) (a p))).congr_mfderiv
    ext v <;> rfl
  have hr : HasMFDerivAt IE ((IE).prod IE) (fun t : M => (a p,t)) (b p)
      (ContinuousLinearMap.inr ℝ E E) := by
    apply ((hasMFDerivAt_const (I:=IE) (I':=IE) (a p) (b p)).prodMk
      (hasMFDerivAt_id (I:=IE) (b p))).congr_mfderiv
    ext v <;> rfl
  have hX : D.comp (ContinuousLinearMap.inl ℝ E E)=(show E→L[ℝ]ℝ from partialX (E:=E) f (a p) (b p)) :=
    (hd.hasMFDerivAt.comp (a p) (f:=fun t : M => (t,b p)) hl).mfderiv.symm
  have hY : D.comp (ContinuousLinearMap.inr ℝ E E)=(show E→L[ℝ]ℝ from partialY (E:=E) f (a p) (b p)) :=
    (hd.hasMFDerivAt.comp (b p) (f:=fun t : M => (a p,t)) hr).mfderiv.symm
  have hab := (ha.contMDiffAt (x:=p) |>.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
    (hb.contMDiffAt (x:=p) |>.mdifferentiableAt (by simp)).hasMFDerivAt
  erw [(hd.hasMFDerivAt.comp p (f:=fun t : M => (a t,b t)) hab).mfderiv]
  let Da : E→L[ℝ]E:=mfderiv IE IE a p
  let Db : E→L[ℝ]E:=mfderiv IE IE b p
  ext v
  have hXv:=congrArg (fun A:E→L[ℝ]ℝ => A (Da v)) hX
  have hYv:=congrArg (fun A:E→L[ℝ]ℝ => A (Db v)) hY
  change D (Da v,0)=_ at hXv
  change D (0,Db v)=_ at hYv
  change D (Da v,Db v)=_
  calc
    _=D ((Da v,0)+(0,Db v)) := by rw [Prod.mk_add_mk,add_zero,zero_add]
    _=D (Da v,0)+D (0,Db v) := D.map_add _ _
    _=_ := by rw [hXv,hYv];rfl

/-- True criticality of the original middle action is the exact cancellation. -/
theorem middle_critical_iff (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (x y z : M) : mfderiv IE IR (fun w : M => f (x,w)+f (w,y)) z=0 ↔
      (show E→L[ℝ]ℝ from partialY (E:=E) f x z)+
        (show E→L[ℝ]ℝ from partialX (E:=E) f z y)=0 := by
  have hs:=slices_smooth f hf x y
  erw [mfderiv_add
    (hs.2.contMDiffAt.mdifferentiableAt (by simp))
    (hs.1.contMDiffAt.mdifferentiableAt (by simp))]
  rfl

/-- Joint smoothness of the actual eliminated action from the derived smooth selector. -/
theorem iterate_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z : M×M→M) (hz : ContMDiff 𝓘(ℝ,E×E) IE ∞ z) :
    ContMDiff 𝓘(ℝ,E×E) IR ∞ (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by
    rwa [modelWithCornersSelf_prod] at hz
  rw [modelWithCornersSelf_prod]
  exact (hf'.comp (contMDiff_fst.prodMk hz')).add
    (hf'.comp (hz'.prodMk contMDiff_snd))

/-- Original first endpoint differential, after actual critical cancellation. -/
theorem iterate_partialX (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z : M×M→M) (hz : ContMDiff 𝓘(ℝ,E×E) IE ∞ z)
    (hc : ∀ x y : M,mfderiv IE IR (fun w : M => f (x,w)+f (w,y)) (z (x,y))=0)
    (x y : M) : partialX (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y=
      partialX (E:=E) f x (z (x,y)) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by
    rwa [modelWithCornersSelf_prod] at hz
  have hzx : ContMDiff IE IE ∞ (fun t : M => z (t,y)) :=
    hz'.comp (contMDiff_id.prodMk contMDiff_const)
  have h1 : ContMDiff IE IR ∞ (fun t : M => f (t,z (t,y))) :=
    hf'.comp (contMDiff_id.prodMk hzx)
  have h2 : ContMDiff IE IR ∞ (fun t : M => f (z (t,y),y)) :=
    hf'.comp (hzx.prodMk contMDiff_const)
  have hcancel:=(middle_critical_iff f hf x y (z (x,y))).1 (hc x y)
  have hs : (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (t,z (t,y))+f (z (t,y),y)) x)=
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (t,z (t,y))) x)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (z (t,y),y)) x) :=
    mfderiv_add (h1.contMDiffAt.mdifferentiableAt (by simp))
      (h2.contMDiffAt.mdifferentiableAt (by simp))
  have hid : (show E→L[ℝ]E from mfderiv IE IE (fun t:M => t) x)=ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_id (I:=IE) x).mfderiv
  have hd1:=pair_derivative f hf (fun t:M => t) (fun t:M => z (t,y)) contMDiff_id hzx x
  have hd2:=pair_derivative f hf (fun t:M => z (t,y)) (fun _:M => y) hzx contMDiff_const x
  change (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (t,z (t,y))+f (z (t,y),y)) x)=_
  refine hs.trans ?_
  rw [hd1,hd2]
  simp only [hid,mfderiv_const,ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_zero,add_zero,add_assoc]
  rw [←ContinuousLinearMap.add_comp,hcancel,ContinuousLinearMap.zero_comp,add_zero]

/-- Original second endpoint differential, with the same eliminated middle critical point. -/
theorem iterate_partialY (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z : M×M→M) (hz : ContMDiff 𝓘(ℝ,E×E) IE ∞ z)
    (hc : ∀ x y : M,mfderiv IE IR (fun w : M => f (x,w)+f (w,y)) (z (x,y))=0)
    (x y : M) : partialY (E:=E) (fun xy : M×M => f (xy.1,z xy)+f (z xy,xy.2)) x y=
      partialY (E:=E) f (z (x,y)) y := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by
    rwa [modelWithCornersSelf_prod] at hz
  have hzy : ContMDiff IE IE ∞ (fun t : M => z (x,t)) :=
    hz'.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : ContMDiff IE IR ∞ (fun t : M => f (x,z (x,t))) :=
    hf'.comp (contMDiff_const.prodMk hzy)
  have h2 : ContMDiff IE IR ∞ (fun t : M => f (z (x,t),t)) :=
    hf'.comp (hzy.prodMk contMDiff_id)
  have hcancel:=(middle_critical_iff f hf x y (z (x,y))).1 (hc x y)
  have hs : (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (x,z (x,t))+f (z (x,t),t)) y)=
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (x,z (x,t))) y)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (z (x,t),t)) y) :=
    mfderiv_add (h1.contMDiffAt.mdifferentiableAt (by simp))
      (h2.contMDiffAt.mdifferentiableAt (by simp))
  have hid : (show E→L[ℝ]E from mfderiv IE IE (fun t:M => t) y)=ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_id (I:=IE) y).mfderiv
  have hd1:=pair_derivative f hf (fun _:M => x) (fun t:M => z (x,t)) contMDiff_const hzy y
  have hd2:=pair_derivative f hf (fun t:M => z (x,t)) (fun t:M => t) hzy contMDiff_id y
  change (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (x,z (x,t))+f (z (x,t),t)) y)=_
  refine hs.trans ?_
  rw [hd1,hd2]
  simp only [hid,mfderiv_const,ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_zero,zero_add]
  rw [←add_assoc,←ContinuousLinearMap.add_comp,hcancel,ContinuousLinearMap.zero_comp,zero_add]

#print axioms pair_derivative
#print axioms middle_critical_iff
#print axioms iterate_smooth
#print axioms iterate_partialX
#print axioms iterate_partialY
end CannasHarness.Smooth.Ch05IterateDifferential
