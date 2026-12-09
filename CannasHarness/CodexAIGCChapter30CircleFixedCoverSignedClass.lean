import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2
import CannasHarness.CodexAIGCUnnumbered18ScalarNormalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
private theorem functionZeroForm_inChart (H : B → ℝ) (p : B) :
    Form.inChart (functionZeroForm (E := E) H) p =
      (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (H ((chartAt E p).symm y))) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem functionZeroForm_smoothOn {U : Set B} {H : B → ℝ}
    (hH : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U) :
    (functionZeroForm (E := E) H).IsSmoothOn U := by
  intro p
  rw [functionZeroForm_inChart]
  have hS : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm
      (formChartDomain (E := E) U p) :=
    contMDiffOn_chart_symm.mono inter_subset_left
  have hC : ContDiffOn ℝ ∞ (H ∘ (chartAt E p).symm) (formChartDomain (E := E) U p) :=
    contMDiffOn_iff_contDiffOn.mp (hH.comp hS (fun _ hx => hx.2))
  exact hC.continuousLinearMap_comp
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap

theorem exteriorDerivative_functionZeroForm_at (H : B → ℝ) (p : B)
    (hH : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H p) :
    Form.exteriorDerivative (functionZeroForm (E := E) H) p = scalarDifferentialForm H p := by
  let e := chartAt E p
  have hs : p ∈ e.source := mem_chart_source E p
  have ht : e p ∈ e.target := e.map_source hs
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    mdifferentiable_chart (I := 𝓘(ℝ, E)) p
  have hv : e.symm (e p) = p := e.left_inv hs
  have hc : fderivWithin ℝ (H ∘ e.symm) e.target (e p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p)) := by
    rw [fderivWithin_of_isOpen e.open_target ht, ← mfderiv_eq_fderiv]
    have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (e.symm (e p)) :=
      hv.symm ▸ hH.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e p) hh (he.mdifferentiableAt_symm ht)
    let D : B → E →L[ℝ] ℝ := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H q
    let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p)
    have hD : D (e.symm (e p)) = D p := congrArg D hv
    exact hcomp.trans (congrArg (fun L : E →L[ℝ] ℝ => L.comp S) hD)
  have hcoords : Form.inChart (functionZeroForm (E := E) H) p =
      (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) ((H ∘ e.symm) y)) :=
    functionZeroForm_inChart H p
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart (functionZeroForm (E := E) H) p) e.target (e p))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) = _
  rw [hcoords, extDerivWithin_constOfIsEmpty _ hd, hc]
  apply ContinuousAlternatingMap.ext
  intro v
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p
  change D ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p))
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) (v 0))) = D (v 0)
  exact congrArg D (congrArg (fun L : E →L[ℝ] E => L (v 0)) (he.symm_comp_deriv hs))


#print axioms functionZeroForm_smoothOn
#print axioms exteriorDerivative_functionZeroForm_at

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
private theorem derivative_zero_at {k : ℕ} (x : B) :
    (0 : Form E B k).exteriorDerivative x = 0 := by
  have h : ChartDifferentiableAt (0 : Form E B k) x := by
    unfold ChartDifferentiableAt
    have he : Form.inChart (0 : Form E B k) x = 0 := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact differentiableAt_const _
  have hsum := exteriorDerivative_add_at (0 : Form E B k) 0 x h h
  rw [zero_add] at hsum
  exact add_left_cancel (hsum.symm.trans (add_zero _).symm)

variable {U : ι → Set B}

/-- A global closed two-form, restricted to the first column of the fixed cover. -/
def curvatureTotal (hU : ∀ i, IsOpen (U i)) (β : Form E B 2)
    (hβ : β.IsSmooth) (hclosed : β.exteriorDerivative = 0) :
    {z : TotalTwo (E := E) U // z.IsClosed hU} := by
  let z : TotalTwo (E := E) U :=
    ⟨fun i => ⟨β, fun p => (hβ p).mono inter_subset_left⟩,
      fun _ _ => OverlapForm.zero, fun _ _ _ => OverlapForm.zero⟩
  refine ⟨z, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    change β.exteriorDerivative x = 0
    rw [hclosed]
    rfl
  · intro i j x
    change β x - β x - (0 : Form E B 1).exteriorDerivative x = 0
    rw [derivative_zero_at, sub_self, sub_zero]
  · intro i j k x
    change (0 : Form E B 1) x - 0 + 0 + (0 : Form E B 0).exteriorDerivative x = 0
    rw [derivative_zero_at]
    simp
  · intro i j k l x
    change (0 : Form E B 0) x - 0 + 0 - 0 = 0
    simp

/-- The integral cocycle mapped to the (2,0) column by its genuine real zero-forms. -/
def integralCechTotal (hU : ∀ i, IsOpen (U i)) (c : IntegerCechTwo U) :
    {z : TotalTwo (E := E) U // z.IsClosed hU} := by
  let z : TotalTwo (E := E) U :=
    ⟨fun _ => OverlapForm.zero, fun _ _ => OverlapForm.zero,
     fun i j k => ⟨functionZeroForm (fun x => (c.coeff i j k x : ℝ)),
       functionZeroForm_smoothOn (c.cast_smooth hU i j k)⟩⟩
  refine ⟨z, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    exact derivative_zero_at (k := 2) (x : B)
  · intro i j x
    change (0 : Form E B 2) x - 0 - (0 : Form E B 1).exteriorDerivative x = 0
    rw [derivative_zero_at]
    simp
  · intro i j k x
    let g : B → ℝ := fun y => (c.coeff i j k y : ℝ)
    change (0 : Form E B 1) x - 0 + 0 + (functionZeroForm g).exteriorDerivative x = 0
    have hO : IsOpen (triple U i j k) := ((hU i).inter (hU j)).inter (hU k)
    rw [exteriorDerivative_functionZeroForm_at g (x : B)
      (((c.cast_smooth (E := E) hU i j k) x x.property).contMDiffAt (hO.mem_nhds x.property)),
      c.cast_d_zero hU i j k x]
    simp
  · intro i j k l x
    change functionZeroForm (E := E) (fun y => (c.coeff j k l y : ℝ)) x -
      functionZeroForm (E := E) (fun y => (c.coeff i k l y : ℝ)) x +
      functionZeroForm (E := E) (fun y => (c.coeff i j l y : ℝ)) x -
      functionZeroForm (E := E) (fun y => (c.coeff i j k y : ℝ)) x = 0
    apply ContinuousAlternatingMap.ext
    intro v
    exact c.cast_delta_zero i j k l x x.property.1.1.1 x.property.1.1.2 x.property.1.2 x.property.2

#print axioms curvatureTotal
#print axioms integralCechTotal


section Principal
variable {P F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  [FiniteDimensional ℝ E]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : ι → PrincipalChart (F := E) act π}

/-- The sign-correct equality in the genuine fixed-cover total quotient.
It assumes smoothness of the local section pullbacks and smooth, closed
negative curvature; it does not assert a global comparison isomorphism. -/
theorem principalConnection_fixedCoverTotalH2_eq
    (h : IsPrincipalBundle (F := E) act π) (f : RealTransitionLifts C)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (ha : ∀ i, (Form.pullback (E := E) (C i).section α).IsSmoothOn (C i).patch)
    (β : Form E B 2) (hβ : α.exteriorDerivative = Form.pullback π β)
    (hβs : (-β).IsSmooth) (hβc : (-β).exteriorDerivative = 0) :
    let hU : ∀ i, IsOpen (chartPatches C i) := fun i => (C i).open_patch
    (Quotient.mk (totalTwoSetoid (E := E) hU) (integralCechTotal hU (principalIntegerCechCocycle h f))
      : FixedCoverTotalH2 (E := E) hU) =
      Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU (-β) hβs hβc) := by
  dsimp only
  apply Quotient.sound
  let hU : ∀ i, IsOpen (chartPatches C i) := fun i => (C i).open_patch
  let w : TotalOne (E := E) (chartPatches C) :=
    ⟨fun i => ⟨Form.pullback (C i).section α, ha i⟩,
      fun i j => ⟨functionZeroForm (f.coeff i j),
        functionZeroForm_smoothOn (f.contMDiffOn_standardCircle i j)⟩⟩
  obtain ⟨hc,hm,hf⟩ := principalConnection_totalDegreeTwo_components h f α hα hi hn β hβ
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i x
    change 0 - (-β) x = (Form.pullback (C i).section α).exteriorDerivative x
    rw [hc i x]
    exact zero_sub (-(β x)) |>.trans (neg_neg _)
  · intro i j x
    change (0 : Form E B 1) x - 0 =
      (Form.pullback (E := E) (C j).section α) x - (Form.pullback (E := E) (C i).section α) x -
        (functionZeroForm (f.coeff i j)).exteriorDerivative x
    have hopen := (hU i).inter (hU j)
    rw [exteriorDerivative_functionZeroForm_at (f.coeff i j) (x : B)
      (((f.contMDiffOn_standardCircle i j) x x.property).contMDiffAt (hopen.mem_nhds x.property)),
      hm i j x]
    simp
  · intro i j k x
    change (functionZeroForm (E := E) (fun y =>
      ((principalIntegerCechCocycle h f).coeff i j k y : ℝ))) x - 0 =
      functionZeroForm (E := E) (f.coeff j k) x - functionZeroForm (E := E) (f.coeff i k) x +
        functionZeroForm (E := E) (f.coeff i j) x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [sub_zero]
    exact (hf i j k x).symm

#print axioms principalConnection_fixedCoverTotalH2_eq
end Principal

end CannasHarness.Smooth.Ch30Chern
