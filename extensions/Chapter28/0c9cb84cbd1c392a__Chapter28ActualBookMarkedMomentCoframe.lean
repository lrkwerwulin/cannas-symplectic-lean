import CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch

variable {N I J : Type} [Fintype N] [Fintype I] [Fintype J]
local notation "G" => (N→Circle)
local notation "T" => (J→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D" => CircleProductModel J
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "Jᵈ" => (J→ℝ)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D T := standardCircleProductChartedSpace J

/-- True linear period-one calibration using the derivative
in the unchanged stock circle atlas. -/
def actualStockPeriodEquiv (A:Type) [Fintype A] : (A→ℝ)≃ₗ[ℝ]CircleProductModel A :=
  LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K:=A)).toLinearMap
    actualStockPeriodExponentialJet_bijective

def actualBookMarkedNativeBasis (R:Basis (I⊕J) ℝ (N→ℝ)) : Basis (I⊕J) ℝ Dɢ :=
  R.map (actualStockPeriodEquiv N)

omit [Fintype I] [Fintype J] in
theorem actualBookMarkedNativeBasis_apply (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I⊕J) :
    actualBookMarkedNativeBasis R i=actualStockPeriodExponentialJet (R i) := by
  rw [actualBookMarkedNativeBasis,Basis.map_apply]
  rfl

/-- The real book marked covector reconstructed in the genuine
native basis, from the free coordinates and all signed active
components. No independently supplied ambient readout. -/
def actualBookMarkedNativeMomentRead
    (R:Basis (I⊕J) ℝ (N→ℝ)) (c:Dɢ→L[ℝ]ℝ) (b:Jᵈ) (q:I→ℝ) : Dɢ→L[ℝ]ℝ :=
  c+(((actualBookMarkedNativeBasis R).constr ℝ (Sum.elim q b)).toContinuousLinearMap)

omit [Fintype I] [Fintype J] in
theorem actualBookMarkedNativeMomentRead_apply_basis
    (R:Basis (I⊕J) ℝ (N→ℝ)) (c:Dɢ→L[ℝ]ℝ) (b:Jᵈ) (q:I→ℝ) (i:I⊕J) :
    actualBookMarkedNativeMomentRead R c b q (actualBookMarkedNativeBasis R i)=
      c (actualBookMarkedNativeBasis R i)+Sum.elim q b i := by
  change c (actualBookMarkedNativeBasis R i)+
    (actualBookMarkedNativeBasis R).constr ℝ (Sum.elim q b) (actualBookMarkedNativeBasis R i)=_
  rw [Basis.constr_basis]

omit [Fintype I] [Fintype J] in
/-- Agreement on each marked column determines the whole actual
native covector. -/
theorem actualBookMarkedNativeMomentRead_unique
    (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:Dɢ→L[ℝ]ℝ) (b:Jᵈ) (q:I→ℝ)
    (hI:∀i:I,ν (actualBookMarkedNativeBasis R (Sum.inl i))=
      c (actualBookMarkedNativeBasis R (Sum.inl i))+q i)
    (hJ:∀j:J,ν (actualBookMarkedNativeBasis R (Sum.inr j))=
      c (actualBookMarkedNativeBasis R (Sum.inr j))+b j) :
    ν=actualBookMarkedNativeMomentRead R c b q := by
  let d := actualBookMarkedNativeMomentRead R c b q
  have h : ν.toLinearMap=d.toLinearMap := (actualBookMarkedNativeBasis R).ext (fun i↦by
    change ν (actualBookMarkedNativeBasis R i)=d (actualBookMarkedNativeBasis R i)
    rw [actualBookMarkedNativeMomentRead_apply_basis]
    cases i with
    | inl i => exact hI i
    | inr j => exact hJ j)
  apply ContinuousLinearMap.ext
  intro u
  exact LinearMap.congr_fun h u

/-- Literal primitive free period coordinates give an actual
linear equivalence with the real free-plane dual. -/
def actualBookStockFreePairing : D≃ₗ[ℝ](Jᵈ→ₗ[ℝ]ℝ) :=
  (actualStockPeriodEquiv J).symm.trans ((Pi.basisFun ℝ J).constr ℝ)

theorem actualBookStockFreePairing_basis [DecidableEq J] (j:J) (b:Jᵈ) :
    actualBookStockFreePairing (actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j)) b=b j := by
  let F := actualStockPeriodEquiv J
  let B := Pi.basisFun ℝ J
  change (B.constr ℝ (F.symm (F (B j)))) b=b j
  rw [F.symm_apply_apply]
  have he : B.constr ℝ (B j)=(LinearMap.proj j:Jᵈ→ₗ[ℝ]ℝ) := B.ext (fun k↦by
    rw [B.constr_basis]
    change B j k=B k j
    by_cases h:j=k
    · subst k
      rfl
    · simp [B,Pi.basisFun_apply,h,Ne.symm h])
  rw [he]
  rfl

/-- The true complement monomial formed from the literal marked
free integer columns, in the unaltered stock torus. -/
def actualBookStockFreeMonomial (B:Basis (I⊕J) ℤ (N→ℤ)) : T→*G :=
  integerTorusHom (fun n j↦B (Sum.inr j) n)

omit [Fintype I] in
theorem actualBookStockFreeMonomial_smooth (B:Basis (I⊕J) ℤ (N→ℤ)) :
    ContMDiff Iₜ Iɢ ∞ (actualBookStockFreeMonomial B) :=
  integerTorusHom_smooth (fun n j↦B (Sum.inr j) n)

omit [Fintype I] in
theorem actualBookStockFreeMonomial_derivative_basis [DecidableEq J]
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (j:J) :
    (mfderiv Iₜ Iɢ (actualBookStockFreeMonomial B) (1:T):D→L[ℝ]Dɢ)
      (actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j))=
    actualBookMarkedNativeBasis R (Sum.inr j) := by
  have h := actualIntegerTorusHom_periodJet (fun n j↦B (Sum.inr j) n) ((Pi.basisFun ℝ J) j)
  change _=actualStockPeriodExponentialJet
    (actualRealPeriodMatrix (fun n j↦B (Sum.inr j) n) ((Pi.basisFun ℝ J) j)) at h
  have he : actualRealPeriodMatrix (fun n j↦B (Sum.inr j) n) ((Pi.basisFun ℝ J) j)=R (Sum.inr j) := by
    funext n
    exact (actualRealPeriodMatrix_basis (fun n j↦B (Sum.inr j) n) j n).trans
      (congrFun (hR (Sum.inr j)) n)
  exact h.trans ((congrArg (actualStockPeriodExponentialJet (K:=N)) he).trans
    (actualBookMarkedNativeBasis_apply R (Sum.inr j)).symm)

omit [Fintype I] in
/-- The literal angular derivative of the actual monomial sees
only the affine free plane, with the entire angular coframe
derived; active quadratic contributions vanish in these directions. -/
theorem actualBookMarkedNativeMomentRead_free
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (c:Dɢ→L[ℝ]ℝ) (b:Jᵈ) (q:I→ℝ) (u:D) :
    let F : D→L[ℝ]Dɢ := mfderiv Iₜ Iɢ (actualBookStockFreeMonomial B) (1:T)
    actualBookMarkedNativeMomentRead R c b q (F u)=c (F u)+actualBookStockFreePairing u b := by
  classical
  let F : D→L[ℝ]Dɢ := mfderiv Iₜ Iɢ (actualBookStockFreeMonomial B) (1:T)
  let d := actualBookMarkedNativeMomentRead R c b q
  let P : D≃ₗ[ℝ](Jᵈ→ₗ[ℝ]ℝ) := actualBookStockFreePairing
  let BJ := (Pi.basisFun ℝ J).map (actualStockPeriodEquiv J)
  let L : D→ₗ[ℝ]ℝ := (d-c).toLinearMap.comp F.toLinearMap
  let K : D→ₗ[ℝ]ℝ := (LinearMap.applyₗ (R:=ℝ) b).comp P.toLinearMap
  have hk : L=K := BJ.ext (fun j↦by
    have hB : BJ j=actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j) := by
      rw [Basis.map_apply]
      rfl
    change d (F (BJ j))-c (F (BJ j))=P (BJ j) b
    rw [hB]
    have hd : F (actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j))=
        actualBookMarkedNativeBasis R (Sum.inr j) := actualBookStockFreeMonomial_derivative_basis B R hR j
    rw [hd]
    change actualBookMarkedNativeMomentRead R c b q (actualBookMarkedNativeBasis R (Sum.inr j))-c _=_
    rw [actualBookMarkedNativeMomentRead_apply_basis]
    have hP : P (actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j)) b=b j :=
      actualBookStockFreePairing_basis j b
    rw [hP]
    simp)
  have hf : d (F u)-c (F u)=P u b := LinearMap.congr_fun hk u
  change d (F u)=c (F u)+P u b
  linarith only [hf]

end CannasHarness.Chapter28ActualBookMarkedMomentCoframe
