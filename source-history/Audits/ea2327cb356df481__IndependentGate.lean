import CannasHarness.Chapter30ActualOriginalBookTorusCouplingEquivalence
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawOriginalTorusMoser
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch30ActualCircleCoupling

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "VY" => (J→ℝ)
local notation "BD" => CircleProductModel J
local notation "G" => (J→Circle)
local notation "TD" => (BD→L[ℝ]ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,VY)
local notation "K" => ActualNativeRegularLevelModel V VY
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Actual original rank-two locally free subcase, with no global
freeness or orbifold model hypothesis. The direct jet formula
gives the genuine affine signed curvature values on all ordered
pairs, and the inverse reads off the original moment exactly. -/
theorem raw_book_rank_two_actual_model_to_original_coupling :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD) (hμ : IsMomentMap ψ w μ),
      ψ.IsSymplectic w → IsProperMap μ →
    let f : M→VY := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : VY) (ha : ∀ p : M,f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ (c : ℝ) (hc : 0<c)
      (d : Diffeomorph IKY IV (Z×actualNativeVectorDomainBall VY c)
        (actualNativeVectorMomentBand f hf.continuous a c) ∞)
      (α : J→Form K Z 1),
      let B := actualNativeVectorDomainBall VY c
      let tc : B := ⟨0,Metric.mem_ball_self hc⟩
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=B) β α
      let P : Form (K×VY) (Z×B) 2 := Form.pullback (fun p : Z×B => (d p:M)) w.form
      Ω.IsSymplectic ∧ P=Ω ∧
      (∀ y : actualNativeVectorMomentBand f hf.continuous a c, ((d.symm y).2:VY)=f (y:M)-a) ∧
      (∀ (g : G) (p : Z×B), (d (φ.action g p.1,p.2):M)=ψ.action g (d p:M)) ∧
      (∀ z : Z,(d (z,tc):M)=(z:M)) ∧
      ∀ (p : Z×B) (u v : K×VY), Form.eval₂ P p u v=
        Form.eval₂ β p.1 u.1 v.1+
          ∑ i, (Form.eval₁ (α i) p.1 u.1*v.2 i-u.2 i*Form.eval₁ (α i) p.1 v.1-
            (p.2:VY) i*Form.eval₂ (Form.exteriorDerivative (α i)) p.1 u.1 v.1) := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→VY := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  obtain ⟨c,hc,d,α,hα,hND,hP,hM,hEq,h0⟩ :=
    actual_original_proper_book_torus_local_coupling_equivalence ψ w μ hμ hSymp hProper a ha
  refine ⟨c,hc,d,α,hND,hP,?_,hEq,h0,?_⟩
  · intro y
    have hy := hM (d.symm y)
    rw [d.apply_symm_apply] at hy
    rw [hy,add_sub_cancel_left]
  · intro p u v
    let B := actualNativeVectorDomainBall VY c
    let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
    change Form.eval₂ (Form.pullback (fun p : Z×B => (d p:M)) w.form : Form (K×VY) (Z×B) 2) p u v=_
    rw [hP]
    exact actual_native_vector_coupling_form_eval β α hα p u v

#print axioms raw_book_rank_two_actual_model_to_original_coupling
end CannasHarness.Smooth.Ch30BookCircle.RawOriginalTorusMoser
