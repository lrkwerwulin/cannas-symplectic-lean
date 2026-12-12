import CannasHarness.Chapter30ActualVectorSignedMoserField
import CannasHarness.Chapter30ActualBookTorusCouplingModel

/-! Native exact Moser data for the original rank-many coupling
comparison. The signed field is not stipulated: it is the literal
verified inverse of each true nondegenerate contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling
open CannasHarness.Chapter29StandardCircleProductManifold

section Data
variable {I F Z D G : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace Z] [ChartedSpace F Z] {r : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IH
local notation "Alt2" => ((F×Y) [⋀^Fin 2]→L[ℝ]ℝ)

/-- The literal signed radial integral, with original then model
as its arguments. Keeping the form type fixed also preserves the
canonical product chart under dependent level specialization. -/
def actualNativeVectorSignedMoserPrimitive (σ Ω : Form (F×Y) N 2) : Form (F×Y) N 1 :=
  actualNativeFlatVectorRelativePrimitive (Ω-σ)


/-- A carrier for already verified original data, not an existence
assumption. The concrete original theorem below constructs it. -/
structure ActualVectorMoserPencilData
    (φ : SmoothAction D G F Z) (σ Ω : Form (F×Y) N 2) (P : Form (F×Y) N 1)
    (t₀ : VA) (X : I→D) (δ : ℝ) : Prop where
  radius_pos : 0<δ
  radius_lt : δ<r
  σ_smooth : σ.IsSmooth
  Ω_smooth : Ω.IsSmooth
  σ_closed : σ.IsClosed
  Ω_closed : Ω.IsClosed
  primitive_smooth : P.IsSmooth
  primitive_exact : Form.exteriorDerivative P=Ω-σ
  primitive_zero : ∀ z : Z,P (z,t₀)=0
  primitive_hor : ∀ (p : N) (i : I), Form.eval₁ P p (φ.fundamental (X i) p.1,0)=0
  σ_invariant : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) σ=σ
  Ω_invariant : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) Ω=Ω
  primitive_invariant : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) P=P
  hamiltonian : ∀ (p : N) (v : F×Y) (i : I),
    Form.eval₂ σ p (φ.fundamental (X i) p.1,0) v=v.2 i ∧
    Form.eval₂ Ω p (φ.fundamental (X i) p.1,0) v=v.2 i
  nd : ∀ s∈Icc (-1:ℝ) 2, ∀ p : N, ‖(p.2:Y)‖<δ →
    actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine σ Ω s p)

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D} {δ : ℝ}

/-- Exact signed field is horizontal throughout the true buffer;
the extra same-field covector value is also genuinely zero. -/
theorem ActualVectorMoserPencilData.field_horizontal
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (p : N) (hp : ‖(p.2:Y)‖<δ) :
    let V : F×Y := actualNativeSignedPencilField σ Ω P s p
    V.2=0 ∧ Form.eval₁ P p V=0 :=
  actual_native_vector_signed_pencil_field_horizontal σ Ω P s p
    (fun i => φ.fundamental (X i) p.1) (h.nd s hs p hp)
    (fun i v => h.hamiltonian p v i) (h.primitive_hor p)

omit [FiniteDimensional ℝ F] in
theorem ActualVectorMoserPencilData.field_zero
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) (s : ℝ) (z : Z) :
    actualNativeSignedPencilField σ Ω P s (z,t₀)=0 :=
  actual_native_signed_pencil_field_zero_of_primitive_zero σ Ω P s (z,t₀) (h.primitive_zero z)

theorem ActualVectorMoserPencilData.field_equivariant
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (g : G) (p : N) (hp : ‖(p.2:Y)‖<δ) :
    let a : N→N := actualConstantClockAction φ g
    let L : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a p
    (show F×Y from actualNativeSignedPencilField σ Ω P s (a p))=L (actualNativeSignedPencilField σ Ω P s p) :=
  actual_native_vector_signed_pencil_field_equivariant φ σ Ω P s g p
    (h.nd s hs p hp) (h.nd s hs (actualConstantClockAction φ g p) hp)
    (h.σ_invariant g) (h.Ω_invariant g) (h.primitive_invariant g)

variable [IsManifold 𝓘(ℝ,F) ∞ Z] [CompleteSpace F]
local instance actualVectorMoserProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IY) ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z VA
  rwa [modelWithCornersSelf_prod]

/-- True joint smoothness on the common open physical comparison
buffer, from the actual inverse contraction proof. -/
theorem ActualVectorMoserPencilData.field_smooth
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ) :
    ContMDiffOn IT (IH).tangent ∞
      (fun q : ℝ×N => (⟨q.2,actualNativeSignedPencilField σ Ω P q.1 q.2⟩ : TangentBundle IH N))
      {q : ℝ×N | q.1∈Ioo (-1:ℝ) 2 ∧ ‖(q.2.2:Y)‖<δ} :=
  (actual_native_signed_pencil_field_smoothOn σ Ω h.σ_smooth h.Ω_smooth P h.primitive_smooth).mono
    (fun q hq => h.nd q.1 (Ioo_subset_Icc_self hq.1) q.2 hq.2)
end Data

section Original
variable {I E M : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "VY" => I→ℝ
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,VY)
local notation "K" => ActualNativeRegularLevelModel E VY
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY

/-- Construction of the whole exact Moser data from the actual
original proper Hamiltonian band. No form, primitive or field
hypothesis is added to the original setting. -/
theorem actual_proper_book_torus_signed_moser_pencil_data :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G E M) (w : SymplecticForm E M) (μ : M→TD)
      (hμ : IsMomentMap ψ w μ), ψ.IsSymplectic w → IsProperMap μ →
    let f : M→VY := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : VY) (ha : a∈actualNativeRegularMomentValueSet (E:=E) f),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ (r : ℝ) (hr : 0<r)
      (e : Diffeomorph IKY IE (Z×actualNativeVectorDomainBall VY r)
        (actualNativeVectorMomentBand f hf.continuous a r) ∞) (α : I→Form K Z 1) (δ : ℝ),
      let A := actualNativeVectorDomainBall VY r
      let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
      let g : Z×A→M := fun p => (e p:M)
      let σ : Form (K×VY) (Z×A) 2 := Form.pullback g w.form
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=A) β α
      let P : Form (K×VY) (Z×A) 1 := actualNativeVectorSignedMoserPrimitive σ Ω
      (∀ z t, f (g (z,t))=a+(t:VY)) ∧
      (∀ z : Z, g (z,t₀)=(z:M)) ∧
      (∀ k z t, g (φ.action k z,t)=ψ.action k (g (z,t))) ∧
      ActualVectorMoserPencilData φ σ Ω P t₀ actualBookTorusAxis δ := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→VY := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
  obtain ⟨r,hr,e,α,hM,hZero,hEq,hS,hΩS,hΩC,_hαS,hσI,hΩI,hHam,hSame,hWin⟩ :=
    actual_proper_book_torus_signed_coupling_and_uniform_pencil ψ w μ hμ hSymp hProper a ha
  obtain ⟨δ,hδ,hδr,hND⟩ := hWin
  obtain ⟨hPS,hPE,hPZ,hPH,hPI⟩ := actual_vector_coupling_horizontal_relative_difference φ _ _
    hS.1 hS.2.1 hΩS hΩC hσI hΩI ⟨0,Metric.mem_ball_self hr⟩ rfl actualBookTorusAxis hHam hSame
  exact ⟨r,hr,e,α,δ,hM,hZero,hEq,
    ⟨hδ,hδr,hS.1,hΩS,hS.2.1,hΩC,hPS,hPE,hPZ,hPH,hσI,hΩI,hPI,hHam,hND⟩⟩
end Original

#print axioms ActualVectorMoserPencilData.field_horizontal
#print axioms ActualVectorMoserPencilData.field_zero
#print axioms ActualVectorMoserPencilData.field_equivariant
#print axioms ActualVectorMoserPencilData.field_smooth
#print axioms actual_proper_book_torus_signed_moser_pencil_data
end CannasHarness.Smooth.Ch30BookCircle
