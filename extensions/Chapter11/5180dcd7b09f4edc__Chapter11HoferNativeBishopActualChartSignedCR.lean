import CannasHarness.Chapter11HoferNativeBishopProjectedChartDerivative
import CannasHarness.Chapter11HoferNativeCylindricalAlmostComplex

/-! Actual signed Cauchy--Riemann transport through a genuine
smooth target chart, using both literal inverse derivatives.
These are pointwise identities for the true curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E
local notation "IF" => 𝓘(ℝ,F)
local notation "O" => F→L[ℝ]F

def nativeBishopChartForwardD (Q : OpenPartialHomeomorph (ℝ×M) F) (p : ℝ×M) : O :=
  mfderiv IC IF Q p

def nativeBishopChartInverseD (Q : OpenPartialHomeomorph (ℝ×M) F) (y : F) : O :=
  mfderiv IF IC Q.symm y

def nativeBishopActualChartCylindricalJ
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (Q : OpenPartialHomeomorph (ℝ×M) F) (y : F) : O :=
  let p := Q.symm y
  (nativeBishopChartForwardD Q p).comp
    ((nativeCylindricalJAt α R J p.2).comp (nativeBishopChartInverseD Q y))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_actual_chart_derivatives_inverse
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (p : ℝ×M) (hp : p∈Q.source) :
    LeftInverse (nativeBishopChartInverseD Q (Q p)) (nativeBishopChartForwardD Q p) ∧
    RightInverse (nativeBishopChartInverseD Q (Q p)) (nativeBishopChartForwardD Q p) := by
  have hy : Q p∈Q.target := Q.map_source hp
  have hF := ((hQ p hp).contMDiffAt (Q.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hInv := ((hI (Q p) hy).contMDiffAt (Q.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : ((Q.symm:F→ℝ×M)∘(Q:ℝ×M→F))=ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (Q.open_source.mem_nhds hp) (fun _ h=>Q.left_inv h)
  have hR : ((Q:ℝ×M→F)∘(Q.symm:F→ℝ×M))=ᶠ[𝓝 (Q p)] id :=
    Filter.eventuallyEq_of_mem (Q.open_target.mem_nhds hy) (fun _ h=>Q.right_inv h)
  have hl : (nativeBishopChartInverseD Q (Q p)).comp (nativeBishopChartForwardD Q p)=
      ContinuousLinearMap.id ℝ F :=
    (mfderiv_comp p hInv hF).symm.trans ((hL.mfderiv_eq (I:=IC) (I':=IC)).trans mfderiv_id)
  have hr : (nativeBishopChartForwardD Q p).comp (nativeBishopChartInverseD Q (Q p))=
      ContinuousLinearMap.id ℝ F := by
    have hd : MDifferentiableAt IC IF Q (Q.symm (Q p)) := (Q.left_inv hp).symm ▸ hF
    have h := mfderiv_comp (Q p) hd hInv
    rw [Q.left_inv hp] at h
    exact h.symm.trans ((hR.mfderiv_eq (I:=IF) (I':=IF)).trans mfderiv_id)
  exact ⟨fun v=>DFunLike.congr_fun hl v,fun v=>DFunLike.congr_fun hr v⟩

theorem native_bishop_actual_chart_J_intertwines
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (p : ℝ×M) (hp : p∈Q.source) (v : F) :
    nativeBishopActualChartCylindricalJ α R J Q (Q p) (nativeBishopChartForwardD Q p v)=
      nativeBishopChartForwardD Q p (nativeCylindricalJAt α R J p.2 v) := by
  have e := (native_bishop_actual_chart_derivatives_inverse Q hQ hI p hp).1 v
  unfold nativeBishopActualChartCylindricalJ
  rw [Q.left_inv hp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e]

theorem native_bishop_actual_chart_cylindrical_J_square
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (y : F) (hy : y∈Q.target) (v : F) :
    let A := nativeBishopActualChartCylindricalJ α R J Q y
    A (A v)=-v := by
  let p := Q.symm y
  let A := nativeBishopActualChartCylindricalJ α R J Q y
  let D := nativeBishopChartForwardD Q p
  let B := nativeBishopChartInverseD Q y
  let C := nativeCylindricalJAt α R J p.2
  have hp : p∈Q.source := Q.map_target hy
  have hpy : Q p=y := Q.right_inv hy
  have hR' : D (B v)=v := by
    have h := (native_bishop_actual_chart_derivatives_inverse Q hQ hI p hp).2 v
    change D (nativeBishopChartInverseD Q (Q p) v)=v at h
    rw [hpy] at h
    exact h
  have hA (w : F) : A (D w)=D (C w) := by
    have h := native_bishop_actual_chart_J_intertwines α R J Q hQ hI p hp w
    rw [hpy] at h
    exact h
  change A (A v)=-v
  calc
    _=A (A (D (B v))) := congrArg (fun q=>A (A q)) hR'.symm
    _=D (C (C (B v))) := by rw [hA,hA]
    _=-v := by
      rw [show C (C (B v))= -(B v) from native_cylindrical_J_at_square α R hR J hJ hJJ p.2 _,
        map_neg,hR']

theorem actual_native_bishop_signed_CR_in_actual_projected_target
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (u : P→M) (a : P→ℝ) (z : P)
    (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z)
    (hz : (a z,u z)∈Q.source) :
    let v := fun q=>Q (a q,u q)
    let A := nativeBishopActualChartCylindricalJ α R J Q
    v z∈Q.target ∧
      HasFDerivAt v ((nativeBishopChartForwardD Q (a z,u z)).comp
        (mfderiv IP IC (fun q=>(a q,u q)) z)) z ∧
      (CylindricalCRAt α R (J (u z)) u a z ↔
        fderiv ℝ v z domainT=A (v z) (fderiv ℝ v z domainS)) := by
  let h := fun q=>(a q,u q)
  let v := Q∘h
  let p := h z
  let D := nativeBishopChartForwardD Q p
  let D₀ := mfderiv IP IC h z
  let A := nativeBishopActualChartCylindricalJ α R J Q
  let C := nativeCylindricalJAt α R J (u z)
  have Cdiff : MDifferentiableAt IP IC h z :=
    ha.mdifferentiableAt.prodMk hu
  have Qdiff : MDifferentiableAt IC IF Q p :=
    ((hQ p hz).contMDiffAt (Q.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hv : HasFDerivAt v (D.comp D₀) z :=
    (Qdiff.hasMFDerivAt.comp z Cdiff.hasMFDerivAt).hasFDerivAt
  have hDer (w : P) : fderiv ℝ v z w=D (D₀ w) :=
    DFunLike.congr_fun hv.fderiv w
  refine ⟨Q.map_source hz,hv,?_⟩
  refine (actual_native_symplectization_CR_iff_product_equation α R hR J hJ u a z hu ha).trans ?_
  change D₀ domainT=C (D₀ domainS) ↔ fderiv ℝ v z domainT=A (Q p) (fderiv ℝ v z domainS)
  rw [hDer domainT,hDer domainS,native_bishop_actual_chart_J_intertwines α R J Q hQ hI p hz]
  have hInj : Injective D := (native_bishop_actual_chart_derivatives_inverse Q hQ hI p hz).1.injective
  exact ⟨fun h=>congrArg D h,fun h=>hInj (show D (D₀ domainT)=D (C (D₀ domainS)) from h)⟩

#print axioms native_bishop_actual_chart_derivatives_inverse
#print axioms native_bishop_actual_chart_J_intertwines
#print axioms native_bishop_actual_chart_cylindrical_J_square
#print axioms actual_native_bishop_signed_CR_in_actual_projected_target
end CannasHarness.Smooth.Ch11HoferNativeBubble
