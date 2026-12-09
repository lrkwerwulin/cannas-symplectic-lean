import CannasHarness.CodexAIGCChapter30NativeIFTPrimitiveTensorTransport
import CannasHarness.CodexAIGCChapter30NativeFixedPointCartanValue

/-! Actual compact Cartan localization using the original coefficients,
their real invariant extensions, and the genuine moving connection.
No prescribed local coefficient or primitive matching remains. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter Metric MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

private theorem ite_regrade_smooth {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] {k l : ℕ}
    (h : k=l) (B : Form E N k) (hB : B.IsSmooth) : (regradeForm h B).IsSmooth := by
  subst l
  exact hB

private theorem ite_regrade_exteriorDerivative {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] {k l : ℕ}
    (h : k=l) (B : Form E N k) :
    (regradeForm h B).exteriorDerivative = regradeForm (congrArg (·+1) h) B.exteriorDerivative := by
  subst l
  rfl

/-- Genuine real Cartan localization in the stated positive atlas and
its original Haar normalization. A fallback normalized moving
connection and disjoint actual weighted charts are explicitly given.
All model coefficient extensions, the moving-locus primitive, and its
local agreements are constructed from the original Cartan forms. -/
theorem genuineWeightedExcision_originalCartanCoefficients
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (hfixed : (a.movingLocus : Set M)ᶜ = range p)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (θ₀ : NativeCircleConnection a.movingAction)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
      (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
      ∑ i, nativeZeroScalar (α 0).val (p i) *
        ((2*Real.pi)^(m+1) / ∏ j, ((C i).weights j : ℝ)) := by
  classical
  let H := Model (m+1)
  let U := a.movingLocus
  have hr (i : ι) : ∃ ε : ℝ, 0 < ε ∧ closedBall (0 : H) (2*ε) ⊆ (C i).chart.target := by
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp ((C i).chart.open_target.mem_nhds (C i).zero_mem_target)
    refine ⟨r/4,div_pos hr (by norm_num),?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hrsub
  choose ε hε hball using hr
  let A : ∀ i, NativeEvenInvariantForms (blockAction (C i).weights) :=
    fun i k => (C i).invariantCoefficientModel (α k) (hε i) (hball i)
  obtain ⟨θ,hθ⟩ := iftWeightedConnections_glued C hdisj θ₀ ε hε hball
  let α₀ : NativeEvenInvariantForms a.movingAction := fun k => a.movingRestrict (α k)
  let β₀ (i : ι) : NativeEvenInvariantForms (blockAction (C i).weights).movingAction :=
    fun k => (blockAction (C i).weights).movingRestrict (A i k)
  let e : 2*m+1=m*2+1 := by omega
  let B := (nativeLocalizationCandidate θ α₀ m).val
  let G := regradeForm e B
  let T := regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val
  have hB : B.IsSmooth := (nativeLocalizationCandidate θ α₀ m).property.1
  have hG : G.IsSmooth := ite_regrade_smooth e B hB
  have hT : T.IsSmooth := ite_regrade_smooth _ _ (α (m+1)).property.1
  have hd : G.exteriorDerivative = Form.pullback (E := E) (Subtype.val : U → M) T := by
    have hdim : Module.finrank ℝ E = 2*(m+1) := by
      rw [Module.finrank_eq_card_basis b₀]
      simp [Nat.mul_comm]
    have h := nativeLocalization_top_exact θ m hdim a.movingAction_generator_ne_zero
      α₀ (a.movingRestrict_evenCartanEquations (m+1) α hα)
    have he : B.exteriorDerivative =
        Form.pullback (E := E) (Subtype.val : U → M) (α (m+1)).val := congrArg Subtype.val h
    unfold G T
    rw [ite_regrade_exteriorDerivative,he,← regradeForm_pullback_actual]
  have hg (i : ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedBall (0 : H) δ,
      Form.pullback (E := H) (C i).chart.symm (nativeOpenFormExtend U G) z =
        nativeOpenFormExtend (Moving (C i).weights)
          (actualWeightedPrimitive (C i).weights (C i).nonzero_weights (A i)) z := by
    refine ⟨ε i / 2,div_pos (hε i) (by norm_num),fun z hz => ?_⟩
    have hzT : z ∈ (C i).chart.target :=
      hball i ((closedBall_subset_closedBall (by linarith [hε i])) hz)
    apply (C i).inverse_zeroExtension_matches G _ hzT
    intro x hx
    let j : (C i).movingDomain → U := Subtype.val
    let f := (C i).movingTarget
    let L := connection (C i).weights (C i).nonzero_weights
    let D := (nativeLocalizationCandidate L (β₀ i) m).val
    have hxz : (f x).val = z := by
      change (C i).chart x.val.val = z
      rw [hx,(C i).chart.right_inv hzT]
    have hc : (f x).val ∈ closedBall (0:H) (ε i) := by
      rw [hxz]
      exact (closedBall_subset_closedBall (by linarith [hε i])) hz
    have hxR : ‖(f x).val‖ < ε i := by
      rw [hxz]
      have hn : ‖z‖ ≤ ε i / 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
      linarith [hε i]
    have hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j := contMDiff_subtype_val
    have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ f := (C i).movingTarget_smooth
    have hcf (k : ℕ) :
        Form.pullback (E := E) j (α₀ k).val x = Form.pullback (E := E) f (β₀ i k).val x :=
      (C i).moving_originalCoefficients_match (α k) (A i k) x
        ((C i).invariantCoefficientModel_eq (α k) (hε i) (hball i) hc)
    have h1 := (hθ i x hxR).1
    have h2 := (hθ i x hxR).2
    change Form.pullback (E := E) j θ.oneForm x = Form.pullback (E := E) f L.oneForm x at h1
    have h2' : Form.pullback (E := E) j θ.oneForm.exteriorDerivative x =
        Form.pullback (E := E) f L.oneForm.exteriorDerivative x := by
      have hD := nativeExteriorDerivative_pullback L.oneForm L.smooth hf
      exact h2.trans (congrFun hD x)
    have hmatch : Form.pullback (E := E) j B x = Form.pullback (E := E) f D x :=
      pullbackLocalizationCandidate_compare j hj f hf θ L α₀ (β₀ i) m x h1 h2' hcf
    change Form.pullback (E := E) j (regradeForm e B) x =
      Form.pullback (E := E) f (regradeForm e D) x
    rw [regradeForm_pullback_actual,regradeForm_pullback_actual]
    have hcast {k l : ℕ} (h : k=l) (X Y : Form E (C i).movingDomain k) (hh : X x = Y x) :
        regradeForm h X x = regradeForm h Y x := by
      subst l
      exact hh
    exact hcast e _ _ hmatch
  have eq := genuineWeightedExcision_withMatchedLocalGerms C ho U hfixed hdisj G hG T hT hd A hg
  change compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m)) T = _
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hzero : (0 : H) ∈ closedBall (0 : H) (ε i) := by
    rw [mem_closedBall,dist_zero_right,norm_zero]
    exact (hε i).le
  have h := (C i).invariantCoefficientModel_eq (α 0) (hε i) (hball i) hzero
  change nativeZeroScalar (A i 0).val (0 : H) = nativeZeroScalar (α 0).val (p i)
  have h' : nativeZeroScalar (A i 0).val (0 : H) =
      nativeZeroScalar (Form.pullback (E := H) (C i).chart.symm (α 0).val) 0 :=
    congrArg (fun D : NativeAlt H 0 => D (fun j => Fin.elim0 j)) h
  exact h'.trans ((nativeZeroScalar_pullback (C i).chart.symm (α 0).val 0).trans
    (congrArg (nativeZeroScalar (α 0).val) (C i).inverse_zero))

end CannasHarness.Smooth.NativeCartanExcision
