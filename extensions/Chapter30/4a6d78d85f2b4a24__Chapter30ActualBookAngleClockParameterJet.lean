import CannasHarness.Chapter30ActualBookAngleClockParameters

/-! Compute the derivative of the actual Euclidean parameter
chart, including unchanged angle and clock and the true native
derivative of the original quotient base's own inverse chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

section SubtypeDerivative
variable {K P : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace P] [ChartedSpace K P]
local notation "IK" => 𝓘(ℝ,K)

/-- The real tangent of the partial inverse to the native
open embedding is identity at every point of its true source. -/
theorem book_open_chart_inverse_subtype_mfderiv (A : Opens P) (hA : Nonempty A)
    (p : P) (hp : p∈A) :
    (show K→L[ℝ] K from mfderiv IK IK (A.openPartialHomeomorphSubtypeCoe hA).symm p)=
      ContinuousLinearMap.id ℝ K := by
  let e := (A.openPartialHomeomorphSubtypeCoe hA).symm
  let i : A→P := Subtype.val
  have hE : MDifferentiableAt IK IK e p :=
    ((book_open_chart_inverse_subtype_smooth A hA).contMDiffAt
      (A.2.mem_nhds hp)).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt IK IK i (e p) :=
    (contMDiff_subtype_val (I:=IK) (U:=A) (n:=∞)).mdifferentiableAt (by simp)
  have hEq : i∘e =ᶠ[𝓝 p] (id : P→P) := by
    filter_upwards [A.2.mem_nhds hp] with z hz
    exact book_open_chart_inverse_subtype_apply A hA z hz
  let L : K→L[ℝ] K := mfderiv IK IK e p
  let R : K→L[ℝ] K := mfderiv IK IK i (e p)
  let T : K→L[ℝ] K := mfderiv IK IK (i∘e) p
  have hR : R=ContinuousLinearMap.id ℝ K := actual_moment_open_subtype_val_mfderiv A (e p)
  have hT : T=R.comp L := mfderiv_comp p hI hE
  have hTid : T=ContinuousLinearMap.id ℝ K := by
    change (show K→L[ℝ] K from mfderiv IK IK (i∘e) p)=_
    rw [hEq.mfderiv_eq,mfderiv_id]
    rfl
  rw [hR,ContinuousLinearMap.id_comp] at hT
  exact hT.symm.trans hTid

end SubtypeDerivative

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*n))) ∞ B]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR

/-- The quotient inverse-chart native derivative survives the
open-subtype restrictions without an extra coordinate factor. -/
theorem book_actual_restricted_base_chart_derivative
    (U : Opens B) (hU : Nonempty U) (b : B) (y : E)
    (hy : y∈bookActualPrincipalBaseDomain (n:=n) U b) :
    (show E→L[ℝ] E from mfderiv IE IE (bookActualRestrictedInverseBaseChart (n:=n) U hU b) y)=
      (show E→L[ℝ] E from mfderiv IE IE (chartAt E b).symm y) := by
  let c := (chartAt E b).symm
  let r := (U.openPartialHomeomorphSubtypeCoe hU).symm
  have hc' : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart_symm
  have hc : MDifferentiableAt IE IE c y :=
    (hc'.contMDiffAt (c.open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt IE IE r (c y) :=
    ((book_open_chart_inverse_subtype_smooth U hU).contMDiffAt
      (U.2.mem_nhds hy.2)).mdifferentiableAt (by simp)
  let L : E→L[ℝ] E := mfderiv IE IE c y
  let R : E→L[ℝ] E := mfderiv IE IE r (c y)
  let T : E→L[ℝ] E := mfderiv IE IE (r∘c) y
  have hR : R=ContinuousLinearMap.id ℝ E :=
    book_open_chart_inverse_subtype_mfderiv U hU (c y) hy.2
  have hT : T=R.comp L := mfderiv_comp y hr hc
  rw [hR,ContinuousLinearMap.id_comp] at hT
  exact hT

/-- Exact real derivative of all three coordinates of the
actual parameter map. There is no substituted chart jet or
backdoor normalization of the two last columns. -/
theorem actual_book_angle_clock_parameter_derivative
    (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c)
    (x : V) (hx : x∈(actualBookAngleClockParameters (n:=n) U hU b c hc).source) (v : V) :
    let p := actualBookAngleClockParameters (n:=n) U hU b c hc
    let l := bookAmbientAngleClockCoordinates n
    let y := l x
    let L : E→L[ℝ] E := mfderiv IE IE (chartAt E b).symm y.1.1
    let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS p x
    T v=((L (l v).1.1,(l v).1.2),(l v).2) := by
  let l := bookAmbientAngleClockCoordinates n
  let y := l x
  let turn := actualBookOpenTurn
  let clock := nativeMomentInterval c
  let hA : Nonempty turn := ⟨actualBookHalfTurn⟩
  let hT : Nonempty clock := ⟨⟨0,⟨neg_lt_zero.mpr hc,hc⟩⟩⟩
  let e := bookActualRestrictedInverseBaseChart (n:=n) U hU b
  let a := (turn.openPartialHomeomorphSubtypeCoe hA).symm
  let t := (clock.openPartialHomeomorphSubtypeCoe hT).symm
  let g : (E×ℝ)×ℝ→(U×actualBookOpenTurn)×nativeMomentInterval c :=
    Prod.map (Prod.map e a) t
  let L : E→L[ℝ] E := mfderiv IE IE (chartAt E b).symm y.1.1
  let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS (g∘l) x
  change T v=((L (l v).1.1,(l v).1.2),(l v).2)
  rw [actual_book_angle_clock_parameter_source] at hx
  have hB : y.1.1∈bookActualPrincipalBaseDomain (n:=n) U b := hx.1.1
  have hAng : y.1.2∈turn := hx.1.2
  have hTime : y.2∈clock := hx.2
  have hs : y.1.1∈e.source :=
    (book_actual_restricted_base_chart_source (n:=n) U hU b).symm ▸ hB
  let E₀ : E→L[ℝ] E := mfderiv IE IE e y.1.1
  have hE₀ : E₀=L := book_actual_restricted_base_chart_derivative (n:=n) U hU b _ hB
  have he₀ : HasMFDerivAt IE IE e y.1.1 E₀ :=
    (((book_actual_restricted_base_chart_smooth (n:=n) U hU b).contMDiffAt
      (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : HasMFDerivAt IE IE e y.1.1 L := hE₀ ▸ he₀
  have ha : HasMFDerivAt IR IR a y.1.2 (ContinuousLinearMap.id ℝ ℝ) := by
    rw [←book_open_chart_inverse_subtype_mfderiv turn hA _ hAng]
    exact (((book_open_chart_inverse_subtype_smooth turn hA).contMDiffAt
      (turn.2.mem_nhds hAng)).mdifferentiableAt (by simp)).hasMFDerivAt
  have ht : HasMFDerivAt IR IR t y.2 (ContinuousLinearMap.id ℝ ℝ) := by
    rw [←book_open_chart_inverse_subtype_mfderiv clock hT _ hTime]
    exact (((book_open_chart_inverse_subtype_smooth clock hT).contMDiffAt
      (clock.2.mem_nhds hTime)).mdifferentiableAt (by simp)).hasMFDerivAt
  let M : ((E×ℝ)×ℝ)→L[ℝ] ((E×ℝ)×ℝ) :=
    (L.prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ)
  let D₁ : (E×ℝ)→L[ℝ] (E×ℝ) := mfderiv IP IP (Prod.map e a) y.1
  let D₂ : ℝ→L[ℝ] ℝ := mfderiv IR IR t y.2
  let A₁ : ℝ→L[ℝ] ℝ := mfderiv IR IR a y.1.2
  have hA₁ : A₁=ContinuousLinearMap.id ℝ ℝ := ha.mfderiv
  have hD₁ : D₁=E₀.prodMap A₁ := mfderiv_prodMap he.mdifferentiableAt ha.mdifferentiableAt
  have hD₂ : D₂=ContinuousLinearMap.id ℝ ℝ := ht.mfderiv
  have hg₀ : HasMFDerivAt IS IS g y (D₁.prodMap D₂) := (he.prodMap ha).prodMap ht
  have hgEq : D₁.prodMap D₂=M := by rw [hD₁,hD₂,hE₀,hA₁]
  have hg : HasMFDerivAt IS IS g y M := hgEq ▸ hg₀
  let B₀ : V→L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap)
  let A₀ : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap)
  let T₀ : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap
  have hB₀ : HasMFDerivAt IV IE B₀ x B₀ := B₀.hasFDerivAt.hasMFDerivAt
  have hA₀ : HasMFDerivAt IV IR A₀ x A₀ := A₀.hasFDerivAt.hasMFDerivAt
  have hT₀ : HasMFDerivAt IV IR T₀ x T₀ := T₀.hasFDerivAt.hasMFDerivAt
  have hl : HasMFDerivAt IV IS l x l.toContinuousLinearMap := (hB₀.prodMk hA₀).prodMk hT₀
  have hTotal : T=M.comp l.toContinuousLinearMap := (hg.comp x hl).mfderiv
  rw [hTotal]
  rfl

#print axioms book_open_chart_inverse_subtype_mfderiv
#print axioms book_actual_restricted_base_chart_derivative
#print axioms actual_book_angle_clock_parameter_derivative
end CannasHarness.Smooth.Ch30BookCircle
