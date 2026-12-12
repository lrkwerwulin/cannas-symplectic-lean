import CannasHarness.Chapter07ActualBorelPolynomialJets

/-! Actual parameterized Borel theorem for compactly supported smooth
spatial coefficient functions, built by the explicitly tuned smooth
series and factorial-normalized time monomials. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff BigOperators

namespace CannasHarness.Chapter07ActualParametricBorelRealization
open Chapter07ActualBorelTailControl Chapter07ActualBorelSmoothSeries Chapter07ActualBorelPolynomialJets
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E

/-- Differentiating the actual affine time inclusion differentiates
in the repeated positive unit time direction in full spacetime. -/
theorem iteratedDeriv_time_affine (G : P→V) (hG : ContDiff ℝ ∞ G)
    (k : ℕ) (x : E) (t : ℝ) :
    iteratedDeriv k (fun u=>G (u,x)) t=iteratedFDeriv ℝ k G (t,x) (fun _=>(1,0)) := by
  let J : ℝ→L[ℝ]P := ContinuousLinearMap.inl ℝ ℝ E
  let Gx : P→V := fun z=>G ((0,x)+z)
  have hGx : ContDiff ℝ ∞ Gx := hG.comp (contDiff_const.add contDiff_id)
  have hEq : (fun u=>G (u,x))=Gx ∘ J := by
    funext u
    simp [Gx,J]
  have hShift : iteratedFDeriv ℝ k Gx (J t)=iteratedFDeriv ℝ k G (t,x) := by
    have h := iteratedFDerivWithin_comp_add_left (𝕜:=ℝ) (f:=G) (s:=(univ:Set P)) k (0,x) (J t)
    simpa [Gx,J,iteratedFDerivWithin_univ] using h
  have hk : (k : ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr le_top
  rw [hEq,iteratedDeriv_eq_iteratedFDeriv,J.iteratedFDeriv_comp_right hGx t hk, hShift]
  rfl

/-- Fixed evaluation of a bounded multilinear map is itself an actual
bounded linear map, hence it commutes with a genuine summable series. -/
def evalSpacetimeDirections {k : ℕ} (v : Fin k→P) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k=>P) V→L[ℝ]V :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin k=>P) V→ₗ[ℝ]V from
    {toFun:=fun A=>A v, map_add':=fun _ _=>rfl, map_smul':=fun _ _=>rfl}).mkContinuous
    (∏i,‖v i‖) (fun A=>by
      change ‖A v‖≤(∏i,‖v i‖)*‖A‖
      exact (A.le_opNorm v).trans_eq (mul_comm _ _))

variable [CompleteSpace V]

/-- All prescribed smooth, compactly supported spatial time-jet
functions are realized by one joint C∞ model function, in the actual
one-dimensional time derivative at t=0. -/
theorem actual_parametric_borel_exact_timeJets (a : ℕ→E→V)
    (ha : ∀ n,ContDiff ℝ ∞ (a n)) (hc : ∀ n,HasCompactSupport (a n)) :
    ∃ G : P→V,ContDiff ℝ ∞ G ∧
      ∀ (k : ℕ) (x : E),iteratedDeriv k (fun t=>G (t,x)) 0=a k x := by
  let g : ℕ→P→V := borelPolynomialPiece a
  have hg : ∀ n,ContDiff ℝ ∞ (g n) := fun n=>borelPolynomialPiece_smooth a n (ha n)
  have hgc : ∀ n,HasCompactSupport (g n) := fun n=>borelPolynomialPiece_compactSupport a n (hc n)
  obtain ⟨δ,hδ,hL,hDer⟩ := exists_actual_smooth_borel_scaled_sum g hg hgc
  let f : ℕ→P→V := fun n=>borelScaled (g n) n (δ n)
  let L : P→V := fun q=>∑' n,f n q
  refine ⟨L,hL,?_⟩
  intro k x
  let v : Fin k→P := fun _=>(1,0)
  let ev := evalSpacetimeDirections (V:=V) v
  obtain ⟨hSum,hDL⟩ := hDer k (0,x)
  have hJet (n : ℕ) : ev (iteratedFDeriv ℝ k (f n) (0,x))=if k=n then a n x else 0 := by
    have hn : ContDiff ℝ ∞ (f n) := borelScaled_smooth (g n) (hg n) n (δ n)
    change iteratedFDeriv ℝ k (f n) (0,x) v=_
    rw [←iteratedDeriv_time_affine (f n) hn k x 0]
    exact borelScaledPolynomial_exact_timeJet a n k (hδ n).1 x
  rw [iteratedDeriv_time_affine L hL k x 0]
  change ev (iteratedFDeriv ℝ k L (0,x))=a k x
  rw [show iteratedFDeriv ℝ k L (0,x)=∑' n,iteratedFDeriv ℝ k (f n) (0,x) from hDL]
  rw [ev.map_tsum hSum]
  change (∑' n,ev (iteratedFDeriv ℝ k (f n) (0,x)))=a k x
  rw [tsum_congr hJet,tsum_eq_single k]
  · simp
  · intro n hn
    simp [Ne.symm hn]

#print axioms iteratedDeriv_time_affine
#print axioms actual_parametric_borel_exact_timeJets
end CannasHarness.Chapter07ActualParametricBorelRealization
