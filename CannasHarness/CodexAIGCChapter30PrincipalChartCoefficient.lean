import CannasHarness.CodexAIGCChapter30OrbitTimeCoefficient

/-! Cannas da Silva §30.3, author PDF physical203 / printed195, b015–017.
Pointwise native principal-product chart coefficient, not a measure theorem. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Module Equiv
open scoped Manifold ContDiff Topology BigOperators
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge Ch17WedgeCombinatorics
  Ch17TopFormLinearity

section SignedTuple
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k n : ℕ}

/-- In a right wedge with a line covector, the last insertion has positive
sign. The nonlast insertions disappear under the stated exact vanishing. -/
theorem cylinder_wedge_right_last (b : Basis (Fin n) ℝ P)
    (A : AlternatingFiber P k) (f : P →L[ℝ] ℝ) (v : Fin (k+1) → P)
    (h : ∀ i ≠ Fin.last k, f (v i) = 0 ∨ A (i.removeNth v) = 0) :
    wedgeCAM b A (degreeOne f) v = A ((Fin.last k).removeNth v) * f (v (Fin.last k)) := by
  classical
  rw [wedgeCAM_gradedComm_apply,wedgeCAM_one_apply]
  have hv (i : Fin (k+1)) (hi : i ≠ Fin.last k) :
      (-1:ℤ)^i.val • (f (v i) * A (i.removeNth v)) = 0 := by
    rcases h i hi with he | he
    · rw [he,zero_mul,smul_zero]
    · rw [he,mul_zero,smul_zero]
  rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi => hv i hi)]
  · simp only [Fin.val_last,Nat.mul_one,Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_zsmul,mul_comm]
  · simp

/-- The base alternating covector kills every insertion that still
contains the vertical last column, regardless of the connection on the other columns. -/
theorem cylinder_pullback_wedge_vertical_last (b : Basis (Fin n) ℝ P)
    (A : AlternatingFiber Q k) (D : P →L[ℝ] Q) (f : P →L[ℝ] ℝ)
    (u : Fin k → P) (o : P) (ho : D o = 0) :
    wedgeCAM b (A.compContinuousLinearMap D) (degreeOne f) (Fin.snoc u o) =
      A (D ∘ u) * f o := by
  let v : Fin (k+1) → P := Fin.snoc u o
  change wedgeCAM b (A.compContinuousLinearMap D) (degreeOne f) v = _
  rw [cylinder_wedge_right_last]
  · congr 1
    · change A (D ∘ (Fin.last k).removeNth v) = _
      congr 1
      funext i
      simp [v]
    · simp [v]
  · intro i hi
    right
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    apply A.map_coord_zero j
    change D (v (i.succAbove j)) = 0
    rw [hj]
    simp [v,ho]

/-- In the ordered chart with time last, dx contributes +1 exactly. -/
theorem cylinder_pullback_wedge_time_last (b : Basis (Fin n) ℝ (P × ℝ))
    (A : AlternatingFiber P k) (u : Fin k → P) :
    wedgeCAM b (A.compContinuousLinearMap (ContinuousLinearMap.fst ℝ P ℝ))
      (degreeOne (ContinuousLinearMap.snd ℝ P ℝ))
      (Fin.snoc (fun i => (u i,0)) (0,1)) = A u := by
  let v : Fin (k+1) → P × ℝ := Fin.snoc (fun i => (u i,0)) (0,1)
  change wedgeCAM b (A.compContinuousLinearMap (ContinuousLinearMap.fst ℝ P ℝ))
    (degreeOne (ContinuousLinearMap.snd ℝ P ℝ)) v = _
  rw [cylinder_wedge_right_last]
  · have hv : v (Fin.last k) = (0,1) := Fin.snoc_last _ _
    rw [hv]
    change A (ContinuousLinearMap.fst ℝ P ℝ ∘ (Fin.last k).removeNth v) * 1 = _
    rw [mul_one]
    congr 1
    funext i
    simp [v]
  · intro i hi
    left
    refine Fin.lastCases ?_ ?_ i hi
    · intro h
      exact (h rfl).elim
    · intro j _
      simp [v]

end SignedTuple

section Actual
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}

local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "IL" => 𝓘(ℝ,EL)
local notation "IB" => 𝓘(ℝ,FL)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance (priority := 10) chartProduct : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ

private def frame' (n : ℕ) : Basis (Fin n) ℝ (RealCoordinates n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def principalTimeRows (u : Fin (2*m) → EL) (orbit : EL) : Fin (2*(m+1)) → EL × ℝ :=
  let v : Fin (2*m+1) → EL := Fin.snoc u orbit
  Fin.snoc (fun i => (v i,0)) (0,1)

set_option maxHeartbeats 350000 in
/-- Actual signed top coefficient with an arbitrary vertical last-on-level
column. No horizontality assumption on the section is hidden. -/
theorem couplingForm_native_velocity_coefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : α.IsSmooth)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ)) (z : Z) (x : ℝ)
    (u : Fin (2*m) → EL) (o : EL)
    (ho : (mfderiv IL IB R.quotient z : EL →L[ℝ] FL) o = 0) :
    (((↑(m+1).factorial : ℝ)⁻¹) •
      fiberWedgePower b (couplingForm R.quotient R.reduced α (z,x)) (m+1))
      (principalTimeRows u o) =
    ((↑m.factorial : ℝ)⁻¹) *
      (affineBaseTopForm R β x (R.quotient z))
        ((mfderiv IL IB R.quotient z : EL →L[ℝ] FL) ∘ u) * Form.eval₁ α z o := by
  rw [couplingForm_normalized_orbitTopForm R α hα β hβ b z x]
  change (↑m.factorial : ℝ)⁻¹ *
    wedgeCAM b ((orbitTopForm R α β x z).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ EL ℝ)) (degreeOne (ContinuousLinearMap.snd ℝ EL ℝ))
      (Fin.snoc (fun i => ((Fin.snoc u o : Fin (2*m+1) → EL) i,0)) (0,1)) = _
  rw [cylinder_pullback_wedge_time_last]
  let A := affineBaseTopForm R β x (R.quotient z)
  let D : EL →L[ℝ] FL := mfderiv IL IB R.quotient z
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EL) (F := ℝ) (0 : Fin 1)
  let l := C.symm (α z)
  have hC : degreeOne l = α z := C.apply_symm_apply (α z)
  have hl : l o = Form.eval₁ α z o :=
    congrArg (fun f : AlternatingFiber EL 1 => f ![o]) hC
  change _ * wedgeCAM (frame' (2*m+1)) (A.compContinuousLinearMap D) (α z) (Fin.snoc u o) = _
  rw [← hC,cylinder_pullback_wedge_vertical_last _ A D l u o ho,hl]
  change (↑m.factorial : ℝ)⁻¹ * (A (D ∘ u) * Form.eval₁ α z o) =
    (↑m.factorial : ℝ)⁻¹ * A (D ∘ u) * Form.eval₁ α z o
  exact (mul_assoc _ _ _).symm


def reducedNativeRows (y : B) : Fin (2*m) → FL :=
  let c := chartAt FL y
  fun i => (mfderiv IB IB c.symm (c y) : FL →L[ℝ] FL) (EuclideanSpace.single i 1)

def principalSectionRows (s : B → Z) (y : B) : Fin (2*m) → EL :=
  (mfderiv IB IL s y : FL →L[ℝ] EL) ∘ reducedNativeRows y

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] [IsManifold 𝓘(ℝ,FL) ∞ B] in
private theorem section_projection_chain (π : Z → B) (hπ : ContMDiff IL IB ∞ π)
    (s : B → Z) (y : B) (hs : ContMDiffAt IB IL ∞ s y)
    (he : π ∘ s =ᶠ[𝓝 y] id) :
    (mfderiv IL IB π (s y) : EL →L[ℝ] FL) ∘ principalSectionRows s y = reducedNativeRows y := by
  have HC := mfderiv_comp y (hπ.mdifferentiableAt (by simp) (x := s y))
    (hs.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at HC
  funext i
  exact (DFunLike.congr_fun HC (reducedNativeRows y i)).symm

omit [IsManifold 𝓘(ℝ,FL) ∞ B] in
private theorem reducedNativeRows_inChart
    (A : Form FL B (2*m)) (y : B) :
    A y (reducedNativeRows y) =
      Form.inChart A y ((chartAt FL y) y) (fun i => EuclideanSpace.single i 1) := by
  let c := chartAt FL y
  have h : c.symm (c y) = y := c.left_inv (mem_chart_source FL y)
  unfold Form.inChart Form.pullback
  rw [show (chartAt FL y).symm ((chartAt FL y) y) = y from h]
  rfl

set_option maxHeartbeats 400000 in
/-- Bundle-chart coefficient in the ordered base/orbit/time directions.
The base derivatives are the inverse of the actual native reduced chart,
not an arbitrary ambient model. -/
theorem principalSection_coupling_chart_coefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : α.IsSmooth)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ)) (x : ℝ)
    (s : B → Z) (y : B) (hs : ContMDiffAt IB IL ∞ s y)
    (hS : R.quotient ∘ s =ᶠ[𝓝 y] id) (o : EL)
    (ho : (mfderiv IL IB R.quotient (s y) : EL →L[ℝ] FL) o = 0) :
    (((↑(m+1).factorial : ℝ)⁻¹) •
      fiberWedgePower b (couplingForm R.quotient R.reduced α (s y,x)) (m+1))
      (principalTimeRows (principalSectionRows s y) o) =
    ((↑m.factorial : ℝ)⁻¹) *
      Form.inChart (affineBaseTopForm R β x) y ((chartAt FL y) y)
        (fun i => EuclideanSpace.single i 1) * Form.eval₁ α (s y) o := by
  rw [couplingForm_native_velocity_coefficient R α hα β hβ b (s y) x _ o ho]
  have hD := section_projection_chain R.quotient R.principal.projection_smooth s y hs hS
  have h0 : R.quotient (s y) = y := hS.eq_of_nhds
  rw [hD,h0,reducedNativeRows_inChart]

/-- Actual local principal-product section obtained from the native chart
inverse at a fixed circle coordinate. -/
theorem principalProduct_actual_section
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (y : B) :
    ∃ U : Set B, IsOpen U ∧ y ∈ U ∧
    ∃ e : OpenPartialHomeomorph Z (B × G), e.source = R.quotient ⁻¹' U ∧
      e.target = U ×ˢ (univ : Set G) ∧
      ∀ g : G, let s := fun y' : B => e.symm (y',g)
        ContMDiffOn IB IL ∞ s U ∧ EqOn (R.quotient ∘ s) id U := by
  obtain ⟨U,hU,hy,e,hes,het,_,heS,hproj,_⟩ := R.principal.locally_trivial y
  refine ⟨U,hU,hy,e,hes,het,?_⟩
  intro g
  let f := fun y' : B => (y',g)
  have hF : ContMDiff IB (𝓘(ℝ,FL).prod 𝓘(ℝ,ℝ)) ∞ f := contMDiff_id.prodMk contMDiff_const
  have hf : MapsTo f U e.target := by
    intro p hp
    rw [het]
    exact ⟨hp,mem_univ _⟩
  refine ⟨heS.comp hF.contMDiffOn hf,?_⟩
  intro p hp
  have hmem := hf hp
  have hp' := e.map_target hmem
  exact ((hproj _ hp').symm.trans (congrArg Prod.fst (e.right_inv hmem)))


variable [LieGroup 𝓘(ℝ,ℝ) ∞ G]

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] in
private theorem periodOne_zero (period : PeriodOneCircleCoordinates G)
    (τ : SmoothAction ℝ G EL Z) (z : Z) : periodOneOrbit period τ z 0 = z := by
  change τ.action (period.exponential (1 : Multiplicative ℝ)) z = z
  rw [map_one,τ.one]

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] in
private theorem radianOrbit_zero_deriv (period : PeriodOneCircleCoordinates G)
    (τ : SmoothAction ℝ G EL Z) (z : Z) :
    (mfderiv IR IL (radianOrbit period τ z) 0 : ℝ →L[ℝ] EL) (1:ℝ) =
      (2 * Real.pi)⁻¹ • τ.fundamental (1:ℝ) z := by
  let f := fun t : ℝ => (2 * Real.pi)⁻¹ * t
  let a := periodOneOrbit period τ z
  have hA : ContMDiff IR IL ∞ a := τ.smooth.comp (period.smooth.prodMk contMDiff_const)
  have hf : HasDerivAt f (2 * Real.pi)⁻¹ 0 := by
    simpa [f] using (hasDerivAt_id (0:ℝ)).const_mul (2 * Real.pi)⁻¹
  have hf0 : f 0 = 0 := mul_zero _
  have he : radianOrbit period τ z = a ∘ f := by
    funext t
    change a (t / (2*Real.pi)) = a (f t)
    rw [div_eq_mul_inv,mul_comm]
  have HC := mfderiv_comp (0:ℝ) (hA.mdifferentiableAt (by simp) (x := f 0))
    hf.differentiableAt.mdifferentiableAt
  rw [← he,mfderiv_eq_fderiv,hf.hasFDerivAt.fderiv,hf0] at HC
  let D : ℝ →L[ℝ] EL := mfderiv IR IL a 0
  have HH := DFunLike.congr_fun HC (1:ℝ)
  change _ = D ((ContinuousLinearMap.toSpanSingleton ℝ (2*Real.pi)⁻¹) (1:ℝ)) at HH
  rw [ContinuousLinearMap.toSpanSingleton_apply,one_smul] at HH
  have hrel : D ((2*Real.pi)⁻¹) = (2*Real.pi)⁻¹ • D 1 := by
    conv_lhs => rw [show (2*Real.pi)⁻¹ = (2*Real.pi)⁻¹ • (1:ℝ) by simp]
    rw [map_smul]
  have hD : D (1:ℝ) = τ.fundamental (1:ℝ) (periodOneOrbit period τ z 0) :=
    periodOneOrbit_derivative period τ z 0
  rw [hrel,hD,periodOne_zero] at HH
  exact HH

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] in
private theorem radianOrbit_zero (period : PeriodOneCircleCoordinates G)
    (τ : SmoothAction ℝ G EL Z) (z : Z) : radianOrbit period τ z 0 = z := by
  unfold radianOrbit
  rw [zero_div,periodOne_zero]

set_option maxHeartbeats 500000 in
/-- On the literal local principal chart, using the inverse native reduced
coordinate frame followed by angular and increasing time derivatives, the
signed normalized top coefficient is the reduced one in period-one
coordinates, and that coefficient divided by 2π in radians. -/
theorem principalProduct_coupling_chart_coefficients
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (period : PeriodOneCircleCoordinates G)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ)) (x : ℝ) (y : B) :
    ∃ U : Set B, IsOpen U ∧ y ∈ U ∧
    ∃ e : OpenPartialHomeomorph Z (B × G), e.source = R.quotient ⁻¹' U ∧
      e.target = U ×ˢ (univ : Set G) ∧ ∀ g : G,
      let s := fun y' : B => e.symm (y',g)
      let z := s y
      let o₁ := (mfderiv IR IL (periodOneOrbit period R.action z) 0 : ℝ →L[ℝ] EL) (1:ℝ)
      let o₂ := (mfderiv IR IL (radianOrbit period R.action z) 0 : ℝ →L[ℝ] EL) (1:ℝ)
      let v := ((↑(m+1).factorial : ℝ)⁻¹) •
        fiberWedgePower b (couplingForm R.quotient R.reduced α (z,x)) (m+1)
      let D := ((↑m.factorial : ℝ)⁻¹) *
        Form.inChart (affineBaseTopForm R β x) y ((chartAt FL y) y)
          (fun i => EuclideanSpace.single i 1)
      v (principalTimeRows (principalSectionRows s y) o₁) = D ∧
      v (principalTimeRows (principalSectionRows s y) o₂) = D * (2*Real.pi)⁻¹ := by
  obtain ⟨U,hU,hy,e,hes,het,h⟩ := principalProduct_actual_section R y
  refine ⟨U,hU,hy,e,hes,het,?_⟩
  intro g
  dsimp only
  let s := fun y' : B => e.symm (y',g)
  let z := s y
  let o₁ := (mfderiv IR IL (periodOneOrbit period R.action z) 0 : ℝ →L[ℝ] EL) (1:ℝ)
  let o₂ := (mfderiv IR IL (radianOrbit period R.action z) 0 : ℝ →L[ℝ] EL) (1:ℝ)
  let Dπ : EL →L[ℝ] FL := mfderiv IL IB R.quotient z
  have h₁ : o₁ = R.action.fundamental (1:ℝ) z := by
    exact (periodOneOrbit_derivative period R.action z 0).trans (by rw [periodOne_zero])
  have h₂ : o₂ = (2*Real.pi)⁻¹ • R.action.fundamental (1:ℝ) z :=
    radianOrbit_zero_deriv period R.action z
  have hDo : Dπ (R.action.fundamental (1:ℝ) z) = 0 :=
    principalProjection_fundamental_zero R.action R.quotient R.principal z
  have hD₁ : Dπ o₁ = 0 := by rw [h₁,hDo]
  have hD₂ : Dπ o₂ = 0 := by rw [h₂,map_smul,hDo,smul_zero]
  have hA₁ : Form.eval₁ α z o₁ = 1 := by rw [h₁,hα.2.2]
  have hA₂ : Form.eval₁ α z o₂ = (2*Real.pi)⁻¹ := by
    have H := radianOrbit_connection period R.action α hα z 0
    change Form.eval₁ α (radianOrbit period R.action z 0) o₂ = _ at H
    rw [radianOrbit_zero] at H
    exact H
  have hs := (h g).1.contMDiffAt (hU.mem_nhds hy)
  have hS : R.quotient ∘ s =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with q hq
    exact (h g).2 hq
  have H₁ := principalSection_coupling_chart_coefficient R α hα.1 β hβ b x s y hs hS o₁ hD₁
  have H₂ := principalSection_coupling_chart_coefficient R α hα.1 β hβ b x s y hs hS o₂ hD₂
  rw [hA₁,mul_one] at H₁
  rw [hA₂] at H₂
  exact ⟨H₁,H₂⟩

end Actual

#print axioms cylinder_wedge_right_last
#print axioms cylinder_pullback_wedge_vertical_last
#print axioms cylinder_pullback_wedge_time_last
#print axioms couplingForm_native_velocity_coefficient
#print axioms principalSection_coupling_chart_coefficient
#print axioms principalProduct_actual_section
#print axioms principalProduct_coupling_chart_coefficients
end CannasHarness.Smooth.Ch30LocalDHDensity
