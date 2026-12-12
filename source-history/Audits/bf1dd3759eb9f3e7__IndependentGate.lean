import CannasHarness.Chapter30ActualVectorMoserPencilData
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawSignedField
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
local notation "IH" => 𝓘(ℝ,K×VY)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IH
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- The actual original rank-two moment admits a native signed
jointly smooth horizontal relative Moser field, with literal
contraction against minus the true radial primitive. -/
theorem raw_book_rank_two_actual_horizontal_moser_field :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD) (hμ : IsMomentMap ψ w μ),
      ψ.IsSymplectic w → IsProperMap μ →
    let f : M→VY := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    ∀ (a : VY) (ha : ∀ p : M, f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    letI := actualNativeRegularLevel_isManifold f hf a hZ
    ∃ (r : ℝ) (hr : 0<r)
      (e : Diffeomorph IKY IV (Z×actualNativeVectorDomainBall VY r)
        (actualNativeVectorMomentBand f hf.continuous a r) ∞)
      (α : J→Form K Z 1) (δ : ℝ),
      let A := actualNativeVectorDomainBall VY r
      letI : IsManifold IH ∞ (Z×A) := by
        rw [modelWithCornersSelf_prod]
        exact IsManifold.prod (I:=𝓘(ℝ,K)) (I':=IY) Z A
      let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
      let σ : Form (K×VY) (Z×A) 2 := Form.pullback (E:=K×VY) (fun p : Z×A => (e p:M)) w.form
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=A) β α
      let P : Form (K×VY) (Z×A) 1 := actualNativeVectorSignedMoserPrimitive σ Ω
      0<δ ∧ δ<r ∧
      ContMDiffOn IT (IH).tangent ∞
        (fun q : ℝ×(Z×A) => (⟨q.2,actualNativeSignedPencilField σ Ω P q.1 q.2⟩ :
          TangentBundle IH (Z×A))) {q | q.1∈Ioo (-1:ℝ) 2 ∧ ‖(q.2.2:VY)‖<δ} ∧
      (∀ (s : ℝ) (z : Z), actualNativeSignedPencilField σ Ω P s (z,t₀)=0) ∧
      ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×A, ‖(p.2:VY)‖<δ →
        let X : K×VY := actualNativeSignedPencilField σ Ω P s p
        X.2=0 ∧ Form.eval₁ P p X=0 ∧
        ∀ v : K×VY, Form.eval₂ (actualNativeCouplingAffine σ Ω s) p X v= -Form.eval₁ P p v := by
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
  obtain ⟨r,hr,e,α,δ,_hM,_hZero,_hEq,h⟩ :=
    actual_proper_book_torus_signed_moser_pencil_data ψ w μ hμ hSymp hProper a ha
  refine ⟨r,hr,e,α,δ,h.radius_pos,h.radius_lt,h.field_smooth,h.field_zero,?_⟩
  intro s hs p hp
  exact ⟨(h.field_horizontal s hs p hp).1,(h.field_horizontal s hs p hp).2,
    actual_native_signed_pencil_contraction _ _ _ s p (h.nd s hs p hp)⟩

#print axioms raw_book_rank_two_actual_horizontal_moser_field
end CannasHarness.Smooth.Ch30BookCircle.RawSignedField
