import CannasHarness.Chapter30ActualFlatVectorRelativePrimitive
import CannasHarness.Chapter30PortableScalarFormCalculus

/-! The literal signed comparison difference really has its
horizontal invariant exact relative primitive on the whole native
vector product. No primitive, inverse flow or boundary is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z D G : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {r : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA

/-- The ACTUAL radial integral on the same native product, applied
to the signed difference Omega-sigma, is smooth, exact, vanishes
as a whole ambient covector at zero, kills each true moment
Hamiltonian direction and is invariant under the actual action. -/
theorem actual_vector_coupling_horizontal_relative_difference
    (φ : SmoothAction D G F Z) (σ Ω : Form (F×Y) N 2)
    (hσ : σ.IsSmooth) (hσc : σ.IsClosed) (hΩ : Ω.IsSmooth) (hΩc : Ω.IsClosed)
    (hσI : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) σ=σ)
    (hΩI : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) Ω=Ω)
    (t₀ : VA) (ht : (t₀:Y)=0) (X : I→D)
    (hHam : ∀ (p : N) (v : F×Y) (i : I),
      Form.eval₂ σ p (φ.fundamental (X i) p.1,0) v=v.2 i ∧
      Form.eval₂ Ω p (φ.fundamental (X i) p.1,0) v=v.2 i)
    (hSame : ∀ z u (v : F×Y), Form.eval₂ Ω (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) v) :
    let P := actualNativeFlatVectorRelativePrimitive (Ω-σ)
    P.IsSmooth ∧ Form.exteriorDerivative P=Ω-σ ∧ (∀ z : Z,P (z,t₀)=0) ∧
    (∀ (p : N) (i : I), Form.eval₁ P p (φ.fundamental (X i) p.1,0)=0) ∧
    ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) P=P := by
  let η := Ω-σ
  have hη := actual_native_form_sub_smooth_closed Ω σ hΩ hσ hΩc hσc
  have hη0 (z : Z) (u v : F) : Form.eval₂ η (z,t₀) (u,0) (v,0)=0 := by
    change Form.eval₂ Ω (z,t₀) (u,0) (v,0)-Form.eval₂ σ (z,t₀) (u,0) (v,0)=0
    rw [hSame,sub_self]
  have hP := actual_native_flat_vector_relative_primitive_exact η hη.1 hη.2 t₀ ht hη0
  refine ⟨hP.1,hP.2.1,hP.2.2,?_,?_⟩
  · intro p i
    let U : Z→F := fun z => φ.fundamental (X i) z
    have hHor (q : N) (v : F×Y) : Form.eval₂ η q (U q.1,0) v=0 := by
      change Form.eval₂ Ω q (φ.fundamental (X i) q.1,0) v-
        Form.eval₂ σ q (φ.fundamental (X i) q.1,0) v=0
      rw [(hHam q v i).1,(hHam q v i).2,sub_self]
    exact actual_native_flat_vector_relative_primitive_horizontal η hη.1 U hHor p
  · intro g
    let H := actualConstantClockAction (A:=VA) φ g
    have hSub : (Form.pullback (E:=F×Y) H (Ω-σ))=
        Form.pullback (E:=F×Y) H Ω-Form.pullback (E:=F×Y) H σ := by
      funext p
      apply ContinuousAlternatingMap.ext
      intro w
      rfl
    have hInv : Form.pullback (E:=F×Y) H η=η := by
      change Form.pullback (E:=F×Y) H (Ω-σ)=Ω-σ
      rw [hSub,show Form.pullback (E:=F×Y) H Ω=Ω from hΩI g,
        show Form.pullback (E:=F×Y) H σ=σ from hσI g]
    exact actual_native_flat_vector_relative_primitive_invariant η hη.1 φ g hInv

#print axioms actual_vector_coupling_horizontal_relative_difference
end CannasHarness.Smooth.Ch30BookCircle
