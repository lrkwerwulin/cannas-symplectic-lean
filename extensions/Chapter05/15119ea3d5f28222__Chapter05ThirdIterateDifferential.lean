import CannasHarness.Chapter05TripleCriticalDictionary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05ThirdIterateDifferential
open Ch05NativeCriticalSelector Ch05IterateDifferential Ch05TripleCriticalDictionary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

section Native
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
local instance productManifold : IsManifold 𝓘(ℝ,E×E) ∞ (M×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IE) (n:=∞) M M
local instance middleProductCharts : ChartedSpace ((E×E)×(E×E)) ((M×M)×(M×M)) := by
  change ChartedSpace (ModelProd (E×E) (E×E)) ((M×M)×(M×M))
  infer_instance

/-- Native IFT smoothness of the ACTUAL pair of unique nondegenerate
critical points in the printed third-iterate exercise. -/
theorem triple_selector_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (W : M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) 𝓘(ℝ,E×E) ∞ W := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hF : ContMDiff 𝓘(ℝ,(E×E)×(E×E)) IR ∞
      (fun a:(M×M)×(M×M) => f (a.1.1,a.2.1)+f (a.2.1,a.2.2)+f (a.2.2,a.1.2)) := by
    rw [modelWithCornersSelf_prod]
    exact ((hf'.comp (contMDiff_fst.fst.prodMk contMDiff_snd.fst)).add
      (hf'.comp (contMDiff_snd.fst.prodMk contMDiff_snd.snd))).add
      (hf'.comp (contMDiff_snd.snd.prodMk contMDiff_fst.snd))
  exact smooth_unique_nondegenerate_critical (E:=E×E) (M:=M×M)
    (A:=E×E) (P:=M×M) _ hF W (fun p => hW p.1 p.2)
end Native

/-- The two actual components of a native smooth pair selector are smooth. -/
theorem selector_components_smooth (W : M×M→M×M)
    (hW : ContMDiff 𝓘(ℝ,E×E) 𝓘(ℝ,E×E) ∞ W) :
    ContMDiff 𝓘(ℝ,E×E) IE ∞ (fun xy:M×M => (W xy).1) ∧
      ContMDiff 𝓘(ℝ,E×E) IE ∞ (fun xy:M×M => (W xy).2) := by
  have hW' : ContMDiff ((IE).prod IE) ((IE).prod IE) ∞ W := by
    rwa [modelWithCornersSelf_prod] at hW
  constructor
  · rw [modelWithCornersSelf_prod]
    exact hW'.fst
  · rw [modelWithCornersSelf_prod]
    exact hW'.snd

/-- True joint native smoothness of the ORIGINAL three-edge action. -/
theorem triple_action_smooth (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z u:M×M→M) (hz:ContMDiff 𝓘(ℝ,E×E) IE ∞ z) (hu:ContMDiff 𝓘(ℝ,E×E) IE ∞ u) :
    ContMDiff 𝓘(ℝ,E×E) IR ∞ (fun xy:M×M => f (xy.1,z xy)+f (z xy,u xy)+f (u xy,xy.2)) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by
    rwa [modelWithCornersSelf_prod] at hz
  have hu' : ContMDiff ((IE).prod IE) IE ∞ u := by
    rwa [modelWithCornersSelf_prod] at hu
  rw [modelWithCornersSelf_prod]
  exact ((hf'.comp (contMDiff_fst.prodMk hz')).add (hf'.comp (hz'.prodMk hu'))).add
    (hf'.comp (hu'.prodMk contMDiff_snd))

/-- Genuine original first endpoint derivative after BOTH internal
critical equations cancel, not a supplied derivative identity. -/
theorem triple_action_partialX (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z u:M×M→M) (hz:ContMDiff 𝓘(ℝ,E×E) IE ∞ z) (hu:ContMDiff 𝓘(ℝ,E×E) IE ∞ u)
    (hc : ∀ x y:M,
      (show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y)))=0 ∧
      (show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y)=0)
    (x y:M) :
    partialX (E:=E) (fun xy:M×M => f (xy.1,z xy)+f (z xy,u xy)+f (u xy,xy.2)) x y=
      partialX (E:=E) f x (z (x,y)) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by rwa [modelWithCornersSelf_prod] at hz
  have hu' : ContMDiff ((IE).prod IE) IE ∞ u := by rwa [modelWithCornersSelf_prod] at hu
  have hzx : ContMDiff IE IE ∞ (fun t:M => z (t,y)) := hz'.comp (contMDiff_id.prodMk contMDiff_const)
  have hux : ContMDiff IE IE ∞ (fun t:M => u (t,y)) := hu'.comp (contMDiff_id.prodMk contMDiff_const)
  have h1 : ContMDiff IE IR ∞ (fun t:M => f (t,z (t,y))) := hf'.comp (contMDiff_id.prodMk hzx)
  have h2 : ContMDiff IE IR ∞ (fun t:M => f (z (t,y),u (t,y))) := hf'.comp (hzx.prodMk hux)
  have h3 : ContMDiff IE IR ∞ (fun t:M => f (u (t,y),y)) := hf'.comp (hux.prodMk contMDiff_const)
  have hs : (show E→L[ℝ]ℝ from partialX (E:=E) (fun xy:M×M => f (xy.1,z xy)+f (z xy,u xy)+f (u xy,xy.2)) x y)=
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (t,z (t,y))) x)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (z (t,y),u (t,y))) x)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (u (t,y),y)) x) :=
    (((h1.contMDiffAt (x:=x) |>.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (h2.contMDiffAt (x:=x) |>.mdifferentiableAt (by simp)).hasMFDerivAt).add
      (h3.contMDiffAt (x:=x) |>.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hd1:=pair_derivative f hf (fun t:M => t) (fun t:M => z (t,y)) contMDiff_id hzx x
  have hd2:=pair_derivative f hf (fun t:M => z (t,y)) (fun t:M => u (t,y)) hzx hux x
  have hd3:=pair_derivative f hf (fun t:M => u (t,y)) (fun _:M => y) hux contMDiff_const x
  have hid : (show E→L[ℝ]E from mfderiv IE IE (fun t:M => t) x)=ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_id (I:=IE) x).mfderiv
  let Dz:E→L[ℝ]E:=mfderiv IE IE (fun t:M => z (t,y)) x
  let Du:E→L[ℝ]E:=mfderiv IE IE (fun t:M => u (t,y)) x
  refine hs.trans ?_
  rw [hd1,hd2,hd3]
  simp only [hid,mfderiv_const,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_zero,add_zero]
  change _=(show E→L[ℝ]ℝ from partialX (E:=E) f x (z (x,y)))
  calc
    _=(show E→L[ℝ]ℝ from partialX (E:=E) f x (z (x,y)))+
        ((show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y)))).comp Dz+
        ((show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y)).comp Du := by
      rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.add_comp]
      abel
    _=_ := by rw [(hc x y).1,(hc x y).2];simp only [ContinuousLinearMap.zero_comp,add_zero]

/-- Genuine original second endpoint derivative after actual internal
critical cancellation, in the correct last-edge original covector. -/
theorem triple_action_partialY (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (z u:M×M→M) (hz:ContMDiff 𝓘(ℝ,E×E) IE ∞ z) (hu:ContMDiff 𝓘(ℝ,E×E) IE ∞ u)
    (hc : ∀ x y:M,
      (show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y)))=0 ∧
      (show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y)=0)
    (x y:M) :
    partialY (E:=E) (fun xy:M×M => f (xy.1,z xy)+f (z xy,u xy)+f (u xy,xy.2)) x y=
      partialY (E:=E) f (u (x,y)) y := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by rwa [modelWithCornersSelf_prod] at hf
  have hz' : ContMDiff ((IE).prod IE) IE ∞ z := by rwa [modelWithCornersSelf_prod] at hz
  have hu' : ContMDiff ((IE).prod IE) IE ∞ u := by rwa [modelWithCornersSelf_prod] at hu
  have hzy : ContMDiff IE IE ∞ (fun t:M => z (x,t)) := hz'.comp (contMDiff_const.prodMk contMDiff_id)
  have huy : ContMDiff IE IE ∞ (fun t:M => u (x,t)) := hu'.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : ContMDiff IE IR ∞ (fun t:M => f (x,z (x,t))) := hf'.comp (contMDiff_const.prodMk hzy)
  have h2 : ContMDiff IE IR ∞ (fun t:M => f (z (x,t),u (x,t))) := hf'.comp (hzy.prodMk huy)
  have h3 : ContMDiff IE IR ∞ (fun t:M => f (u (x,t),t)) := hf'.comp (huy.prodMk contMDiff_id)
  have hs : (show E→L[ℝ]ℝ from partialY (E:=E) (fun xy:M×M => f (xy.1,z xy)+f (z xy,u xy)+f (u xy,xy.2)) x y)=
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (x,z (x,t))) y)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (z (x,t),u (x,t))) y)+
      (show E→L[ℝ]ℝ from mfderiv IE IR (fun t:M => f (u (x,t),t)) y) :=
    (((h1.contMDiffAt (x:=y) |>.mdifferentiableAt (by simp)).hasMFDerivAt.add
      (h2.contMDiffAt (x:=y) |>.mdifferentiableAt (by simp)).hasMFDerivAt).add
      (h3.contMDiffAt (x:=y) |>.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hd1:=pair_derivative f hf (fun _:M => x) (fun t:M => z (x,t)) contMDiff_const hzy y
  have hd2:=pair_derivative f hf (fun t:M => z (x,t)) (fun t:M => u (x,t)) hzy huy y
  have hd3:=pair_derivative f hf (fun t:M => u (x,t)) (fun t:M => t) huy contMDiff_id y
  have hid : (show E→L[ℝ]E from mfderiv IE IE (fun t:M => t) y)=ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_id (I:=IE) y).mfderiv
  let Dz:E→L[ℝ]E:=mfderiv IE IE (fun t:M => z (x,t)) y
  let Du:E→L[ℝ]E:=mfderiv IE IE (fun t:M => u (x,t)) y
  refine hs.trans ?_
  rw [hd1,hd2,hd3]
  simp only [hid,mfderiv_const,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_zero,zero_add]
  change _=(show E→L[ℝ]ℝ from partialY (E:=E) f (u (x,y)) y)
  calc
    _=((show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y)))).comp Dz+
        ((show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y)).comp Du+
        (show E→L[ℝ]ℝ from partialY (E:=E) f (u (x,y)) y) := by
      rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.add_comp]
      abel
    _=_ := by rw [(hc x y).1,(hc x y).2];simp only [ContinuousLinearMap.zero_comp,zero_add]

#print axioms triple_selector_smooth
#print axioms selector_components_smooth
#print axioms triple_action_smooth
#print axioms triple_action_partialX
#print axioms triple_action_partialY
end CannasHarness.Smooth.Ch05ThirdIterateDifferential
