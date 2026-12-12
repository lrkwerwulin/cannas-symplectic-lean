import CannasHarness.Chapter28ActualMixedComparisonSectionJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMixedComparisonTensorDescends
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualBookMarkedMoserAnchor
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Chapter28ActualMixedComparisonSectionJets

section Linear
variable {D Y:Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup Y] [Module ℝ Y]

theorem horizontalBilin_eq_transverse (T:LinearMap.BilinForm ℝ (D×Y))
    (hAlt:T.IsAlt) (hT:∀a:D,∀v:D×Y,T (a,0) v=0) :
    ∀u v:D×Y,T u v=T (0,u.2) (0,v.2) := by
  intro u v
  have h₁ : ((u.1,0):D×Y)+(0,u.2)=u := by ext <;> simp
  have h₂ : ((v.1,0):D×Y)+(0,v.2)=v := by ext <;> simp
  have hR (w:D×Y) (a:D) : T w (a,0)=0 := by
    rw [←hAlt.neg_eq (a,0) w,hT,neg_zero]
  calc
    T u v=T (((u.1,0):D×Y)+(0,u.2)) v := congrArg (fun y:D×Y↦T y v) h₁.symm
    _=T (0,u.2) v := by rw [map_add,LinearMap.add_apply,hT,zero_add]
    _=T (0,u.2) (((v.1,0):D×Y)+(0,v.2)) := congrArg (T (0,u.2)) h₂.symm
    _=_ := by rw [map_add,hR,zero_add]
end Linear

variable {L D E Y M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "X" => (L×Y)
local notation "V" => (D×Y)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- Actual horizontality in the angular action removes every
angular slot of the genuine native mixed chart pullback, not just
the same-direction component and not just on the center. -/
theorem actualNativeMixedTensor_eq_at_fixedAngle
    (ψ:SmoothAction D L E M) (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (Δ:Form E M 2)
    (t:L) (y:Y) (hy:(t,y)∈e.source)
    (hOrb:∀l:L,e (l*t,y)=ψ.action l (e (t,y)))
    (hHor:∀a:D,∀w:E,Form.eval₂ Δ (e (t,y)) (ψ.fundamental a (e (t,y))) w=0) :
    ∀u v:V,Form.eval₂ (Form.pullback (e:X→M) Δ) (t,y) u v=
      (Form.pullback (E:=Y) (fun z:Y↦e (t,z)) Δ y) ![u.2,v.2] := by
  let T := actualNativeChartTensorBilinear e Δ (t,y)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (t,y)
  let B : Y→L[ℝ]E := mfderiv Iᵧ Iₘ (fun z:Y↦e (t,z)) y
  have ht (u v:V) : T u v=Form.eval₂ Δ (e (t,y)) (d u) (d v) :=
    actualNativeChartTensorBilinear_eval e Δ (t,y) u v
  have hAlt : T.IsAlt := by
    intro u
    rw [ht]
    exact (Δ (e (t,y))).map_eq_zero_of_eq ![d u,d u] (i:=0) (j:=1) rfl (by decide)
  have hA : ∀u:D,∀v:V,T (u,0) v=0 := by
    intro u v
    obtain ⟨w,hw⟩ := actualNativeMixedChart_angular_jet_range ψ e t y hy hOrb u
    have hw' : d (u,0)=ψ.fundamental w (e (t,y)) := hw
    rw [ht,hw']
    exact hHor w (d v)
  intro u v
  have hu : B u.2=d (0,u.2) := actualNativeMixedChart_fiber_jet e t y hy u.2
  have hv : B v.2=d (0,v.2) := actualNativeMixedChart_fiber_jet e t y hy v.2
  show Form.eval₂ (Form.pullback (e:X→M) Δ) (t,y) u v=
    Form.eval₂ (Form.pullback (E:=Y) (fun z:Y↦e (t,z)) Δ) y u.2 v.2
  exact (actualLocalPullback_eval₂ Δ (e:X→M) (t,y) u v).trans
    ((ht u v).symm.trans ((horizontalBilin_eq_transverse T hAlt hA u v).trans
      ((ht (0,u.2) (0,v.2)).trans
        ((congrArg₂ (Form.eval₂ Δ (e (t,y))) hu.symm hv.symm).trans
          (actualLocalPullback_eval₂ Δ (fun z:Y↦e (t,z)) y u.2 v.2).symm))))

omit [LieGroup 𝓘(ℝ,D) ∞ L] in
/-- The actual slice restriction at any angle equals that at
identity by genuine equivariance and native local invariance at
the actual point. No extension of the form off source is used. -/
theorem actualNativeMixedFixedAngle_eq_identity
    (ψ:SmoothAction D L E M) (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (Δ:Form E M 2)
    (U:Set Y) (hU:IsOpen U)
    (hSource:∀w∈U,(1,w)∈e.source)
    (t:L) (y:Y) (hy:y∈U)
    (hEq:∀w∈U,e (t,w)=ψ.action t (e (1,w)))
    (hPres:∀a b:E,let P : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action t) (e (1,y))
      Form.eval₂ Δ (ψ.action t (e (1,y))) (P a) (P b)=Form.eval₂ Δ (e (1,y)) a b) :
    Form.pullback (E:=Y) (fun w:Y↦e (t,w)) Δ y=
      Form.pullback (E:=Y) (fun w:Y↦e (1,w)) Δ y := by
  let j0 : Y→M := fun w↦e (1,w)
  let jt : Y→M := fun w↦e (t,w)
  let a : M→M := ψ.action t
  have hG : jt=ᶠ[𝓝 y] a ∘ j0 := by
    filter_upwards [hU.mem_nhds hy] with w hw
    exact hEq w hw
  have hJ : ContMDiff Iᵧ Iₓ ∞ (fun w:Y↦((1:L),w)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hMd : MDifferentiableAt Iᵧ Iₘ j0 y :=
    (e.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) (hSource y hy)).comp y
      (hJ.mdifferentiableAt (by simp))
  have ha : ContMDiff Iₘ Iₘ ∞ a := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  let V0 : Y→L[ℝ]E := mfderiv Iᵧ Iₘ j0 y
  let Vt : Y→L[ℝ]E := mfderiv Iᵧ Iₘ jt y
  let P : E→L[ℝ]E := mfderiv Iₘ Iₘ a (j0 y)
  have hD : Vt=P.comp V0 :=
    (Filter.EventuallyEq.mfderiv_eq (I:=Iᵧ) (I':=Iₘ) hG).trans
      (mfderiv_comp y (ha.mdifferentiableAt (by simp)) hMd)
  have he : jt y=a (j0 y) := hEq y hy
  have hPair (u v:Y) : Form.eval₂ Δ (jt y) (Vt u) (Vt v)=Form.eval₂ Δ (j0 y) (V0 u) (V0 v) := by
    have hd (w:Y) : Vt w=P (V0 w) := congrArg (fun z:Y→L[ℝ]E↦z w) hD
    exact (congrArg (fun z:M×(E×E)↦Form.eval₂ Δ z.1 z.2.1 z.2.2)
      (congrArg₂ Prod.mk he (congrArg₂ Prod.mk (hd u) (hd v)))).trans (hPres (V0 u) (V0 v))
  apply ContinuousAlternatingMap.ext
  intro ts
  have heq : ts=![ts 0,ts 1] := by funext i; fin_cases i <;> rfl
  rw [heq]
  change Form.eval₂ (Form.pullback (E:=Y) jt Δ) y (ts 0) (ts 1)=
      Form.eval₂ (Form.pullback (E:=Y) j0 Δ) y (ts 0) (ts 1)
  exact (actualLocalPullback_eval₂ (E:=Y) Δ jt y (ts 0) (ts 1)).trans
    ((hPair (ts 0) (ts 1)).trans (actualLocalPullback_eval₂ (E:=Y) Δ j0 y (ts 0) (ts 1)).symm)

end CannasHarness.Chapter28ActualMixedComparisonTensorDescends
