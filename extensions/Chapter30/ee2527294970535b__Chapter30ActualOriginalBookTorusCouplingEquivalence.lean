import CannasHarness.Chapter30ActualNativeVectorNarrowCoupling
import CannasHarness.Chapter30ActualNativeVectorMomentTubeRestriction

/-! Native arbitrary finite-rank local coupling normal form on the
actual original proper Hamiltonian torus regular band. No free
action, reductions/orbifolds, prescribed local charts/connections,
or supplied integration is imposed. The map has the intended
model-to-original pullback orientation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch30ActualCircleCoupling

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
local notation "IK" => 𝓘(ℝ,K)
local notation "IH" => 𝓘(ℝ,K×VY)
local notation "IKY" => ModelWithCorners.prod IK IY

/-- A full original native moment-preserving equivariant
symplectic comparison from the literal small signed vector
coupling model. This is not a quotient or chamber polynomial. -/
theorem actual_original_proper_book_torus_local_coupling_equivalence :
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
    ∃ (c : ℝ) (hc : 0<c)
      (d : Diffeomorph IKY IE (Z×actualNativeVectorDomainBall VY c)
        (actualNativeVectorMomentBand f hf.continuous a c) ∞)
      (α : I→Form K Z 1),
      let B := actualNativeVectorDomainBall VY c
      let tc : B := ⟨0,Metric.mem_ball_self hc⟩
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=B) β α
      (∀ i, (α i).IsSmooth) ∧ Ω.IsSymplectic ∧
      (Form.pullback (fun q : Z×B => (d q:M)) w.form : Form (K×VY) (Z×B) 2)=Ω ∧
      (∀ (p : Z×B), f (d p:M)=a+(p.2:VY)) ∧
      (∀ (k : G) (p : Z×B), (d (φ.action k p.1,p.2):M)=ψ.action k (d p:M)) ∧
      ∀ z : Z,(d (z,tc):M)=(z:M) := by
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
  have hPF : IsProperMap f := actualBookTorusDualCoordinates.toHomeomorph.isProperMap.comp hProper
  letI : CompactSpace Z := actualNativeRegularLevel_compact_of_originalProper f a hPF
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨r,hr,e,α,hM,hZero,hEq,hS,hΩS,hΩC,hαS,hσI,hΩI,hHam,hSame,hWin⟩ :=
    actual_proper_book_torus_signed_coupling_and_uniform_pencil ψ w μ hμ hSymp hProper a ha
  obtain ⟨δ,hδ,hδr,hND⟩ := hWin
  let A := actualNativeVectorDomainBall VY r
  let N := Z×A
  let Ur := actualNativeVectorMomentBand f hf.continuous a r
  let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
  let g : N→M := fun p => (e p:M)
  let σ : Form (K×VY) N 2 := Form.pullback g w.form
  let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
  let Ω : Form (K×VY) N 2 := actualNativeVectorCouplingForm (A:=A) β α
  let P : Form (K×VY) N 1 := actualNativeVectorSignedMoserPrimitive σ Ω
  obtain ⟨hPS,hPE,hPZ,hPH,hPI⟩ := actual_vector_coupling_horizontal_relative_difference φ σ Ω
    hS.1 hS.2.1 hΩS hΩC hσI hΩI t₀ rfl actualBookTorusAxis hHam hSame
  have h : ActualVectorMoserPencilData φ σ Ω P t₀ actualBookTorusAxis δ :=
    ⟨hδ,hδr,hS.1,hΩS,hS.2.1,hΩC,hPS,hPE,hPZ,hPH,hσI,hΩI,hPI,hHam,hND⟩
  obtain ⟨Φ,hΦ,_⟩ := exists_actual_vector_moser_suspension_complete_equivariant_flow h
  let c := δ/4
  have hc : 0<c := by dsimp [c]; linarith
  have hcr : c≤r := by dsimp [c]; linarith
  let B := actualNativeVectorDomainBall VY c
  let tC : B := ⟨0,Metric.mem_ball_self hc⟩
  let S := Z×B
  let U := actualNativeVectorMomentBand f hf.continuous a c
  let j : S→N := actualNativeVectorMoserNarrowIncl hcr
  have hEqModels : IH=IKY := modelWithCornersSelf_prod
  let eB : Diffeomorph IH IE N Ur ∞ :=
    ⟨e.toEquiv,hEqModels.symm ▸ e.contMDiff,hEqModels.symm ▸ e.symm.contMDiff⟩
  obtain ⟨eT,heT⟩ := actual_native_vector_original_moment_tube_restrict f hf.continuous a hcr eB
    (fun p => hM p.1 p.2)
  let kF := actualNativeVectorMoserNarrowDiffeomorph h Φ hΦ hcr (le_refl c)
  let k := kF.symm
  let d₀ : Diffeomorph IH IE S U ∞ := k.trans eT
  let d : Diffeomorph IKY IE S U ∞ :=
    ⟨d₀.toEquiv,hEqModels ▸ d₀.contMDiff,hEqModels ▸ d₀.symm.contMDiff⟩
  let gT : S→M := fun p => (eT p:M)
  have hT : ContMDiff IH IE ∞ gT := contMDiff_subtype_val.comp eT.contMDiff
  have hg : ContMDiff IH IE ∞ g := contMDiff_subtype_val.comp eB.contMDiff
  have hj : ContMDiff IH IH ∞ j := actual_native_vector_moser_narrow_incl_smooth hcr
  have hE (p : S) : gT p=g (j p) := heT p
  have hσJ : (Form.pullback j σ : Form (K×VY) S 2)=Form.pullback gT w.form := by
    change (Form.pullback j (Form.pullback g w.form : Form (K×VY) N 2) : Form (K×VY) S 2)=_
    rw [←actual_native_form_pullback_comp j g hj hg]
    exact congrArg (fun e' : S→M => (Form.pullback e' w.form : Form (K×VY) S 2)) (funext hE).symm
  have hEqPull := actual_native_vector_moser_narrow_endpoint_pullback h Φ hΦ hcr (le_refl c)
  have hK : (Form.pullback k (Form.pullback j σ : Form (K×VY) S 2) : Form (K×VY) S 2)=Form.pullback j Ω :=
    actual_native_two_form_pullback_inverse kF _ _ hEqPull
  have hModel : (Form.pullback j Ω : Form (K×VY) S 2)=actualNativeVectorCouplingForm (A:=B) β α :=
    actual_native_vector_coupling_form_narrow hcr β α hαS
  have hPull : (Form.pullback (fun p : S => (d p:M)) w.form : Form (K×VY) S 2)=
      actualNativeVectorCouplingForm (A:=B) β α := by
    change (Form.pullback (gT ∘ k) w.form : Form (K×VY) S 2)=_
    rw [actual_native_form_pullback_comp k gT k.contMDiff hT w.form,←hσJ,hK,hModel]
  have hGeom := actual_native_vector_moser_narrow_endpoint_geometric h Φ hΦ hcr (le_refl c) tC rfl rfl
  have hkm (p : S) : ((k p).2:VY)=(p.2:VY) := by
    have h' := hGeom.1 (k p)
    change ((kF (k p)).2:VY)=((k p).2:VY) at h'
    rw [kF.apply_symm_apply] at h'
    exact h'.symm
  have hke (s : G) (p : S) : k (φ.action s p.1,p.2)=(φ.action s (k p).1,(k p).2) := by
    apply kF.injective
    change kF (k (φ.action s p.1,p.2))=kF (φ.action s (k p).1,(k p).2)
    rw [kF.apply_symm_apply,hGeom.2.1,kF.apply_symm_apply]
  have hkz (z : Z) : k (z,tC)=(z,tC) := by
    apply kF.injective
    change kF (k (z,tC))=kF (z,tC)
    rw [kF.apply_symm_apply,hGeom.2.2]
  refine ⟨c,hc,d,α,hαS,?_,hPull,?_,?_,?_⟩
  · change (actualNativeVectorCouplingForm (A:=B) β α).IsSymplectic
    rw [←hPull]
    exact actual_native_vector_band_diffeomorph_symplectic_pullback U d w
  · intro p
    change f (gT (k p))=a+(p.2:VY)
    rw [hE]
    have hMom (q : N) : f (g q)=a+(q.2:VY) := hM q.1 q.2
    exact (hMom (j (k p))).trans (congrArg (a+·) (hkm p))
  · intro s p
    change gT (k (φ.action s p.1,p.2))=ψ.action s (gT (k p))
    rw [hE,hE,hke]
    exact hEq s (k p).1 (j (k p)).2
  · intro z
    change gT (k (z,tC))=(z:M)
    rw [hkz,hE]
    exact hZero z

#print axioms actual_original_proper_book_torus_local_coupling_equivalence
end CannasHarness.Smooth.Ch30BookCircle
