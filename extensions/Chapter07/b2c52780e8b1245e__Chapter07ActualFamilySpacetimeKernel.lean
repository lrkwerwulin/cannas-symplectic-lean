import CannasHarness.Chapter07ActualFamilySpacetimeForm
import CannasHarness.Chapter07ActualFlatLeftExtension

/-! Mixed spacetime differential at the identical original slice:
the horizontal lift evaluates to zero on the time direction, while
its actual time derivative gives the forcing covector. The signed
inverse field therefore lies in the genuine closed spacetime kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
noncomputable section
open Set Filter Function Topology Manifold ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualFamilySpacetimeKernel
open Ch07ActualFamilySpacetimeForm Ch07ActualManifoldTimeDerivative
open Ch30ActualCircleCoupling Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "N" => (M×ℝ)
local notation "Alt" k => (E [⋀^Fin k]→L[ℝ]ℝ)
local notation "AltP" k => ((E×ℝ) [⋀^Fin k]→L[ℝ]ℝ)
local instance (priority:=10) mixedSpacetimeChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance mixedSpacetimeManifoldProd : IsManifold IP ∞ N := inferInstance
local instance mixedSpacetimeManifold : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := mixedSpacetimeManifoldProd
  rw [modelWithCornersSelf_prod]
  exact h

private theorem spacetime_alt_two_eval (D : (E×ℝ)→L[ℝ](AltP 1)) (u v : E×ℝ) :
    alternatizeUncurryFin D ![u,v]=D u ![v]-D v ![u] := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h₀ : (0:Fin 2).removeNth ![u,v]=![v] := by funext i; fin_cases i; rfl
  have h₁ : (1:Fin 2).removeNth ![u,v]=![u] := by funext i; fin_cases i; rfl
  norm_num [h₀,h₁,sub_eq_add_neg]

/-- Exact equality of original within time derivative and global
extension time derivative, including the original closed endpoints. -/
theorem native_family_same_time_derivative {k : ℕ} (a A : ℝ→Form E M k)
    (hA : Form.IsSmoothFamily A univ) (hEq : EqOn A a timeInterval)
    (t : ℝ) (ht : t∈timeInterval) :
    manifoldTimeDerivative univ A t=manifoldTimeDerivative timeInterval a t := by
  funext p
  have hD := native_timeSlice_differentiable hA (t:=t) (mem_univ _) p
  rw [differentiableWithinAt_univ] at hD
  have hU := Chapter07ActualFlatLeftExtension.actual_intervalUniqueDiff t ht
  change derivWithin (fun s=>(show Alt k from A s p)) univ t=
    derivWithin (fun s=>(show Alt k from a s p)) timeInterval t
  rw [derivWithin_univ,←hD.hasDerivAt.hasDerivWithinAt.derivWithin hU]
  exact derivWithin_congr (fun s hs=>congrFun (hEq hs) p) (congrFun (hEq ht) p)

/-- This is the actual mixed coefficient with the time vector first,
and uses the original coordinate chart's genuine inverse jets. -/
theorem native_family_horizontal_exterior_mixed (a : ℝ→Form E M 1)
    (ha : Form.IsSmoothFamily a univ) (q : N) (v : E) :
    Form.eval₂ (Form.exteriorDerivative (nativeFamilyHorizontalLift a)) q (0,1) (v,0)=
      Form.eval₁ (manifoldTimeDerivative univ a q.2) q.1 v := by
  let P := nativeFamilyHorizontalLift a
  let c := chartAt E q.1
  let C := chartAt (E×ℝ) q
  let z := C q
  let H := P.inChart q
  let D : (E×ℝ)→L[ℝ](AltP 1) := fderiv ℝ H z
  have hP : P.IsSmooth := native_family_horizontal_lift_smooth a ha
  have hz : z∈C.target := C.map_source (mem_chart_source (E×ℝ) q)
  have hz₀ : z=(c q.1,q.2) := by unfold z C; rw [native_family_spacetime_chart]; rfl
  have hC := C.open_target.mem_nhds hz
  have hH : HasFDerivAt H D z := ((hP q).contDiffAt hC).differentiableAt (by simp) |>.hasFDerivAt
  let U := ContinuousAlternatingMap.apply ℝ (E×ℝ) ℝ (![ (v,0) ] : Fin 1→E×ℝ)
  let V := ContinuousAlternatingMap.apply ℝ (E×ℝ) ℝ (![ (0,1) ] : Fin 1→E×ℝ)
  let W := ContinuousAlternatingMap.apply ℝ E ℝ (![v] : Fin 1→E)
  let aAt : ℝ→Alt 1 := fun s=>a s q.1
  let j : ℝ→E×ℝ := fun s=>(z.1,s)
  have hjz : j q.2=z := by rw [hz₀]; rfl
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ E ℝ) q.2 :=
    hasFDerivAt_prodMk_right z.1 q.2
  have hU := ((U.hasFDerivAt (x:=H z)).comp z hH)
  have hU' : HasFDerivAt (fun x=>U (H x)) (U.comp D) (j q.2) := by
    rw [hjz]
    exact hU
  have hT₀ := (hU'.comp q.2 hj).hasDerivAt
  have hT : HasDerivAt (fun s=>U (H (j s))) (D (0,1) ![(v,0)]) q.2 := hT₀
  have hEq : (fun s=>U (H (j s)))=(fun s=>W (aAt s)) := by
    funext s
    have hh : j s∈C.target := by
      change j s∈(chartAt (E×ℝ) q).target
      rw [native_family_spacetime_chart_target]
      exact ⟨by change z.1∈c.target; rw [hz₀]; exact c.map_source (mem_chart_source E q.1),
        mem_univ _⟩
    change U (P.inChart q (j s))=_
    rw [native_family_horizontal_lift_chart a q hh]
    change ((a s).inChart q.1 z.1) (fun i=>((![(v,0)] : Fin 1→E×ℝ) i).1)=W (aAt s)
    have hv : (fun i : Fin 1=>((![(v,0)] : Fin 1→E×ℝ) i).1)=![v] := by
      funext i
      fin_cases i
      rfl
    rw [hv,hz₀,inChart_self_eval]
    rfl
  rw [hEq] at hT
  have hDₐ : DifferentiableAt ℝ aAt q.2 := by
    simpa only [aAt,differentiableWithinAt_univ] using
      native_timeSlice_differentiable ha (t:=q.2) (mem_univ _) q.1
  have hₐ : HasDerivAt (fun s=>W (aAt s)) (W (deriv aAt q.2)) q.2 :=
    (W.hasFDerivAt (x:=aAt q.2)).comp_hasDerivAt q.2 hDₐ.hasDerivAt
  have hTime : D (0,1) ![(v,0)] = Form.eval₁ (manifoldTimeDerivative univ a q.2) q.1 v := by
    have hW : W (deriv aAt q.2) = Form.eval₁ (manifoldTimeDerivative univ a q.2) q.1 v := by
      change W (deriv aAt q.2) = derivWithin aAt univ q.2 ![v]
      rw [derivWithin_univ]
      rfl
    exact hT.deriv.symm.trans (hₐ.deriv.trans hW)
  have hVeq : (fun x=>V (H x))=ᶠ[𝓝 z] (fun _=>0) := by
    filter_upwards [hC] with y hy
    change V (P.inChart q y)=0
    rw [native_family_horizontal_lift_chart a q hy]
    change ((a y.2).inChart q.1 y.1) (fun i=>((![(0,1)] : Fin 1→E×ℝ) i).1)=0
    exact ((a y.2).inChart q.1 y.1).toAlternatingMap.map_coord_zero 0 rfl
  have hV : HasFDerivAt (fun x=>V (H x)) (V.comp D) z := (V.hasFDerivAt (x:=H z)).comp z hH
  have hZeroD : V.comp D=0 := by rw [←hV.fderiv,hVeq.fderiv_eq]; simp
  have hZero : D (v,0) ![(0,1)]=0 :=
    congrArg (fun L : (E×ℝ)→L[ℝ]ℝ=>L (v,0)) hZeroD
  have hExt := exteriorDerivative_inChart P hP q z hz
  change (Form.exteriorDerivative P).inChart q (C q)=_ at hExt
  rw [inChart_self_eval] at hExt
  let dP : AltP 2 := Form.exteriorDerivative P q
  have hExt' : dP=extDerivWithin H C.target z := hExt
  change dP ![(0,1),(v,0)]=_
  rw [hExt']
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds hC,spacetime_alt_two_eval,hTime,hZero,sub_zero]

theorem native_family_moser_spacetime_mixed (σ : Form E M 2) (a : ℝ→Form E M 1)
    (ha : Form.IsSmoothFamily a univ) (q : N) (v : E) :
    Form.eval₂ (nativeFamilyMoserSpacetime σ a) q (0,1) (v,0)=
      Form.eval₁ (manifoldTimeDerivative univ a q.2) q.1 v := by
  have hPr : Form.eval₂ (Form.pullback (Prod.fst : N→M) σ : Form (E×ℝ) N 2)
      q (0,1) (v,0)=0 := by
    rw [actual_native_form_eval₂_pullback]
    have h : (show (E×ℝ)→L[ℝ]E from mfderiv IF IE (Prod.fst : N→M) q)=
        ContinuousLinearMap.fst ℝ E ℝ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_fst
    rw [h]
    exact (σ q.1).toAlternatingMap.map_coord_zero 0 rfl
  change Form.eval₂ (Form.pullback (Prod.fst : N→M) σ : Form (E×ℝ) N 2) q (0,1) (v,0)+
    Form.eval₂ (Form.exteriorDerivative (nativeFamilyHorizontalLift a)) q (0,1) (v,0)=_
  rw [hPr,zero_add,native_family_horizontal_exterior_mixed a ha]

theorem native_family_moser_spacetime_horizontal (σ w : Form E M 2)
    (a : ℝ→Form E M 1) (ha : Form.IsSmoothFamily a univ) (q : N)
    (hExact : (w-σ).IsExteriorDerivative (a q.2)) (u v : E) :
    Form.eval₂ (nativeFamilyMoserSpacetime σ a) q (u,0) (v,0)=Form.eval₂ w q.1 u v := by
  have he := native_family_moser_spacetime_slice σ w a ha q.2 hExact
  have hEval := congrArg (fun X : Form E M 2=>Form.eval₂ X q.1 u v) he
  rw [actual_native_form_eval₂_pullback] at hEval
  have hj : (show E→L[ℝ](E×ℝ) from mfderiv IE IF (fun p : M=>(p,q.2)) q.1) =
      ContinuousLinearMap.inl ℝ E ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  rw [hj] at hEval
  exact hEval

/-- The true signed field together with the original clock speed
one gives a literal kernel vector for the closed spacetime form. -/
theorem native_family_moser_spacetime_null (σ w : Form E M 2) (a : ℝ→Form E M 1)
    (ha : Form.IsSmoothFamily a univ) (q : N)
    (hExact : (w-σ).IsExteriorDerivative (a q.2)) (X : E)
    (hX : ∀ v : E,Form.eval₂ w q.1 X v=
      -Form.eval₁ (manifoldTimeDerivative univ a q.2) q.1 v) (z : E×ℝ) :
    Form.eval₂ (nativeFamilyMoserSpacetime σ a) q (X,1) z=0 := by
  let θ := nativeFamilyMoserSpacetime σ a
  let B : AltP 2 := θ q
  let K := nativePairContraction B
  have hDec : ((X,1):E×ℝ)=(X,0)+(0,1) := by ext <;> simp
  have hHor (v : E) : K (X,1) (v,0)=0 := by
    rw [hDec,map_add,_root_.add_apply,nativePairContraction_eval,nativePairContraction_eval]
    change Form.eval₂ θ q (X,0) (v,0)+Form.eval₂ θ q (0,1) (v,0)=0
    rw [native_family_moser_spacetime_horizontal σ w a ha q hExact,
      native_family_moser_spacetime_mixed σ a ha,hX,neg_add_cancel]
  have hSelf : K (X,1) (X,1)=0 := nativePairContraction_self _ _
  have hVert : K (X,1) (0,1)=0 := by
    calc
      _=K (X,1) (X,0)+K (X,1) (0,1) := by rw [hHor,zero_add]
      _=K (X,1) ((X,0)+(0,1)) := (map_add (K (X,1)) _ _).symm
      _=0 := by rw [←hDec,hSelf]
  have hz : z=(z.1,0)+z.2 • ((0,1):E×ℝ) := by ext <;> simp [smul_eq_mul]
  change B ![(X,1),z]=0
  have he : K (X,1) z=0 := by
    rw [hz,map_add,map_smul,hHor,hVert,smul_zero,add_zero]
  exact (nativePairContraction_eval B (X,1) z).symm.trans he

#print axioms native_family_same_time_derivative
#print axioms native_family_horizontal_exterior_mixed
#print axioms native_family_moser_spacetime_mixed
#print axioms native_family_moser_spacetime_horizontal
#print axioms native_family_moser_spacetime_null
end CannasHarness.Smooth.Ch07ActualFamilySpacetimeKernel

