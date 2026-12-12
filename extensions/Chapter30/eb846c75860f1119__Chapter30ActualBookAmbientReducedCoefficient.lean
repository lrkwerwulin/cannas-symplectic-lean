import CannasHarness.Chapter30ActualBookAmbientCouplingPullbackAt
import CannasHarness.Chapter30ActualPrincipalCouplingCoefficient
import CannasHarness.Chapter30ActualLiouvilleArcJacobian

/-! Actual original ambient Liouville density coefficient
equals the true reduced Liouville coefficient in the original
base atlas, times the measured marking Jacobian. No assumed
horizontal section, flat base chart, or product-volume scalar. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace Matrix
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {O : Opens M} {S : Opens Z}
local notation "J" => nativeMomentInterval c
local notation "X" => (U×actualBookOpenTurn)×J

/-- The genuine extra chart's ambient positive coefficient,
in the standard Euclidean original coordinates, is the
coefficient of the reduced form in its *original base atlas*.
The exact period marking contributes the explicit |scale|. -/
theorem actual_book_ambient_angle_chart_reduced_coefficient
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) S ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B))
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (w : SymplecticForm V M) (omega β : Form E B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B)
    (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β)
    (e : OpenPartialHomeomorph V M)
    (hs : e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source)
    (hChart : ∀ y∈e.source, let q := actualBookAngleClockParameters (n:=n) U hU b c hc y
      e y=(ψ (d q.1,q.2):M))
    (x : V) (hx : x∈e.source) :
    bookLiouvilleOnActualChart (n:=n+1) w e x =
      |j.scale| * liouvilleDensity (n:=n)
        (wred (actualBookAngleClockParameters (n:=n) U hU b c hc x).2)
        b (bookAmbientAngleClockCoordinates n x).1.1 := by
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let q := p x
  let f : X→Z×J := fun p => (d p.1,p.2)
  let l := bookAmbientAngleClockCoordinates n
  let y := l x
  let B₀ : E→L[ℝ] E := mfderiv IE IE (chartAt E b).symm y.1.1
  let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS p x
  let b₀ : Fin (2*n)→E := fun i => B₀ (EuclideanSpace.single i 1)
  let gamma : Form E B 2 := omega-(q.2:ℝ) • β
  let sigma : Form ((E×ℝ)×ℝ) X 2 :=
    Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α)
  let A : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
    fun i k => Form.eval₂ gamma (q.1.1:B) (b₀ i) (b₀ k)
  let K : Matrix (Fin (2*n)⊕Fin 2) (Fin (2*n)⊕Fin 2) ℝ :=
    fun i k => Form.eval₂ sigma q (principalAngleFrame b₀ i) (principalAngleFrame b₀ k)
  let ind := bookAmbientAngleClockIndex n
  have hp : x∈p.source := hs ▸ hx
  have hPoint : (q.1.1:B)=(chartAt E b).symm y.1.1 :=
    (actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x hp).1
  have hPull (u v : V) :
      Form.eval₂ (Form.pullback e w.form : Form V V 2) x u v=Form.eval₂ sigma q (T u) (T v) :=
    actual_book_ambient_angle_chart_native_eval hc hU b d ψ w.form _ hModel e hs hChart x hx u v
  have hC (i : Fin (2*(n+1))) :
      T (EuclideanSpace.single i 1)=principalAngleFrame b₀ (ind i) := by
    have hD : T (EuclideanSpace.single i 1) =
        ((B₀ (l (EuclideanSpace.single i 1)).1.1,(l (EuclideanSpace.single i 1)).1.2),
          (l (EuclideanSpace.single i 1)).2) :=
      actual_book_angle_clock_parameter_derivative (n:=n) U hU b c hc x hp _
    have he : l (EuclideanSpace.single i 1) =
        match ind i with
        | Sum.inl k => ((EuclideanSpace.single k (1:ℝ),0),0)
        | Sum.inr k => if k=0 then ((0,1),0) else ((0,0),1) :=
      actual_book_ambient_angle_clock_standard_column n i
    rw [hD,he]
    cases ind i with
    | inl k => rfl
    | inr k => fin_cases k <;> simp [principalAngleFrame]
  have hStd (i : Fin (2*(n+1))) :
      bookLiouvilleStandardBasis (n+1) i=EuclideanSpace.single i (1:ℝ) := by
    simp [bookLiouvilleStandardBasis,EuclideanSpace.basisFun_apply]
  have hMat : bookLiouvilleSkew (bookLiouvilleStandardBasis (n+1)) (Form.pullback e w.form x)=
      K.submatrix ind ind := by
    ext i k
    change Form.eval₂ (Form.pullback e w.form : Form V V 2) x
      (bookLiouvilleStandardBasis (n+1) i) (bookLiouvilleStandardBasis (n+1) k)=K (ind i) (ind k)
    rw [hStd,hStd,hPull,hC,hC]
  have hK : Real.sqrt K.det = |j.scale| * Real.sqrt A.det :=
    actual_principal_coupling_chart_sqrt_det φ π hπ j s d hA hP omega β α hα hβ hNorm q b₀
  have hBase (i : Fin (2*n)) :
      bookLiouvilleStandardBasis n i=EuclideanSpace.single i (1:ℝ) := by
    simp [bookLiouvilleStandardBasis,EuclideanSpace.basisFun_apply]
  have hMatA :
      bookLiouvilleSkew (bookLiouvilleStandardBasis n) (Form.inChart (wred q.2).form b y.1.1)=A := by
    ext i k
    change Form.eval₂ (Form.pullback (chartAt E b).symm (wred q.2).form : Form E E 2)
      y.1.1 (bookLiouvilleStandardBasis n i) (bookLiouvilleStandardBasis n k)=A i k
    rw [hBase,hBase,actual_native_form_eval₂_pullback (chartAt E b).symm (wred q.2).form,
      hred,←hPoint]
  have hRA : Real.sqrt A.det=liouvilleDensity (n:=n) (wred q.2) b y.1.1 := by
    rw [book_liouville_density_standard_basis,hMatA]
  change Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis (n+1)) (Form.pullback e w.form x)).det =
    |j.scale| * liouvilleDensity (n:=n) (wred q.2) b y.1.1
  rw [hMat,Matrix.det_submatrix_equiv_self,hK,hRA]

#print axioms actual_book_ambient_angle_chart_reduced_coefficient
end CannasHarness.Smooth.Ch30BookCircle
