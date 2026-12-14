import CannasHarness.Chapter26ActualOrbitActionTensor
import CannasHarness.Chapter26ActualOrbitCartanProduct
import CannasHarness.Chapter26ActualOrbitChartFrame
import CannasHarness.Chapter26ActualOrbitChartPullback
import CannasHarness.Chapter26ActualOrbitSmoothBilinearPullback

/-! Actual orbit-action coordinates for Theorem 26.2. The group frame
holds the original left-invariant fields, and the only form used is
the pullback of the given symplectic form along the given action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function Set
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (D × E)
local notation "IP" => 𝓘(ℝ,P)
local notation "TG" => TangentSpace ID (1 : G)
local notation "CG" => extChartAt ID (1 : G)

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
private theorem base_chart_open (p : M) : IsOpen (extChartAt IE p).target := by
  simpa [extChartAt_target] using (chartAt E p).open_target

omit [FiniteDimensional ℝ E] in
private theorem base_chart_inverse_smoothOn (p : M) :
    ContMDiffOn IE IE ∞ (extChartAt IE p).symm (extChartAt IE p).target := by
  intro x hx
  exact contMDiffWithinAt_extChartAt_symm_target (I := IE) (n := ∞) p hx

omit [FiniteDimensional ℝ E] in
private theorem base_chart_inverse_at_center (p : M) (v : E) :
    mfderiv IE IE (extChartAt IE p).symm (extChartAt IE p p) v = v := by
  have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
  rw [ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at h
  exact DFunLike.congr_fun h (show TangentSpace IE (extChartAt IE p p) from v)

private def coordAction (ψ : SmoothAction D G E M) (p : M) (z : P) : M :=
  ψ.action ((CG).symm z.1) ((extChartAt IE p).symm z.2)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem coordAction_smoothOn (ψ : SmoothAction D G E M) (p : M) :
    ContMDiffOn IP IE ∞ (coordAction ψ p) ((CG).target ×ˢ (extChartAt IE p).target) := by
  have hfst : ContMDiff IP ID ∞ (@Prod.fst D E) := contDiff_fst.contMDiff
  have hsnd : ContMDiff IP IE ∞ (@Prod.snd D E) := contDiff_snd.contMDiff
  have hG := (ch26_extChartAt_symm_smoothOn (D := D) (1 : G)).comp hfst.contMDiffOn
    (show MapsTo Prod.fst ((CG).target ×ˢ (extChartAt IE p).target) (CG).target from fun _ hz => hz.1)
  have hM := (base_chart_inverse_smoothOn (E := E) p).comp hsnd.contMDiffOn
    (show MapsTo Prod.snd ((CG).target ×ˢ (extChartAt IE p).target) (extChartAt IE p).target from fun _ hz => hz.2)
  exact ψ.smooth.comp_contMDiffOn (hG.prodMk hM)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem coordAction_smoothAt (ψ : SmoothAction D G E M) (p : M)
    {x : D} {y : E} (hx : x ∈ (CG).target) (hy : y ∈ (extChartAt IE p).target) :
    ContMDiffAt IP IE ∞ (coordAction ψ p) (x,y) :=
  ((coordAction_smoothOn ψ p) (x,y) ⟨hx, hy⟩).contMDiffAt
    (((ch26_extChartAt_target_open (D := D) (1 : G)).prod (base_chart_open (E := E) p)).mem_nhds ⟨hx,hy⟩)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
private theorem mdifferential_horizontal {f : P → M} {x : D} {y : E}
    (hf : MDifferentiableAt IP IE f (x,y)) (u : D) :
    mfderiv IP IE f (x,y) (u,0) = mfderiv ID IE (fun x' => f (x',y)) x u := by
  have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) x y
  have h := mfderiv_comp x hf hi.differentiableAt.mdifferentiableAt
  have hh : mfderiv ID IE (fun x' => f (x',y)) x =
    (mfderiv IP IE f (x,y)).comp (mfderiv ID IP (fun x' : D => (x',y)) x) := h
  rw [mfderiv_eq_fderiv,hi.fderiv] at hh
  exact (DFunLike.congr_fun hh u).symm

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
private theorem mdifferential_vertical {f : P → M} {x : D} {y : E}
    (hf : MDifferentiableAt IP IE f (x,y)) (v : E) :
    mfderiv IP IE f (x,y) (0,v) = mfderiv IE IE (fun y' => f (x,y')) y v := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) x y
  have h := mfderiv_comp y hf hi.differentiableAt.mdifferentiableAt
  have hh : mfderiv IE IE (fun y' => f (x,y')) y =
    (mfderiv IP IE f (x,y)).comp (mfderiv IE IP (fun y' : E => (x,y')) y) := h
  rw [mfderiv_eq_fderiv,hi.fderiv] at hh
  exact (DFunLike.congr_fun hh v).symm

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem coordinates_horizontal (ψ : SmoothAction D G E M) (p : M)
    {x : D} {y : E} (hx : x ∈ (CG).target) (hy : y ∈ (extChartAt IE p).target) (X : TG) :
    mfderiv IP IE (coordAction ψ p) (x,y) (ch26GroupCoordinateField (D := D) X x,0) =
      mfderiv IE IE (ψ.action ((CG).symm x)) ((extChartAt IE p).symm y)
        (ψ.fundamental X ((extChartAt IE p).symm y)) := by
  rw [mdifferential_horizontal ((coordAction_smoothAt ψ p hx hy).mdifferentiableAt (by simp))]
  let q := (extChartAt IE p).symm y
  let O : G → M := fun g => ψ.action g q
  have h1 := ((ch26_extChartAt_symm_smoothOn (D := D) (1 : G)) x hx).contMDiffAt
    ((ch26_extChartAt_target_open (D := D) (1 : G)).mem_nhds hx)
  change mfderiv ID IE (O ∘ (CG).symm) x (ch26GroupCoordinateField (D := D) X x) = _
  rw [mfderiv_comp x ((ch26_orbit_smooth ψ q).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))]
  change mfderiv ID IE O ((CG).symm x) (mfderiv ID ID (CG).symm x
    (ch26GroupCoordinateField (D := D) X x)) = _
  rw [ch26_group_coordinate_field_transport (D := D) X hx]
  exact ch26_genuine_action_horizontal ψ ((CG).symm x) q X

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
private theorem coordinates_vertical (ψ : SmoothAction D G E M) (p : M)
    {x : D} {y : E} (hx : x ∈ (CG).target) (hy : y ∈ (extChartAt IE p).target) (v : E) :
    mfderiv IP IE (coordAction ψ p) (x,y) (0,v) =
      mfderiv IE IE (ψ.action ((CG).symm x)) ((extChartAt IE p).symm y)
        (mfderiv IE IE (extChartAt IE p).symm y v) := by
  rw [mdifferential_vertical ((coordAction_smoothAt ψ p hx hy).mdifferentiableAt (by simp))]
  let A := ψ.action ((CG).symm x)
  have h1 := (base_chart_inverse_smoothOn (E := E) p y hy).contMDiffAt ((base_chart_open (E := E) p).mem_nhds hy)
  change mfderiv IE IE (A ∘ (extChartAt IE p).symm) y v = _
  rw [mfderiv_comp y ((ch26_action_slice_smooth ψ ((CG).symm x)).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))]
  rfl

private def coordTensor (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (p : M) (z : P) : P [⋀^Fin 2]→L[ℝ] ℝ :=
  Form.pullback (E := P) (coordAction ψ p) w.form z

omit [FiniteDimensional ℝ D] [LieGroup ID ∞ G] in
private theorem coordTensor_eval (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (p : M) (z u v : P) :
    coordTensor ψ w p z ![u,v] = Form.eval₂ w.form (coordAction ψ p z)
      (mfderiv IP IE (coordAction ψ p) z u) (mfderiv IP IE (coordAction ψ p) z v) := by
  let L := mfderiv IP IE (coordAction ψ p) z
  have hvec : (fun i : Fin 2 => L (![u,v] i)) = ![L u,L v] := by
    funext i
    fin_cases i <;> rfl
  change (w.form (coordAction ψ p z)) (fun i => L (![u,v] i)) = _
  rw [hvec]
  rfl

omit [FiniteDimensional ℝ D] in
private theorem coordTensor_hh (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : M)
    {x : D} {y : E} (hx : x ∈ (CG).target) (hy : y ∈ (extChartAt IE p).target) (X Y : TG) :
    coordTensor ψ w p (x,y) ![(ch26GroupCoordinateField (D := D) X x,0),(ch26GroupCoordinateField (D := D) Y x,0)] =
      ch26OrbitCoefficient ψ w ((extChartAt IE p).symm y) X Y := by
  rw [coordTensor_eval,coordinates_horizontal ψ p hx hy X,coordinates_horizontal ψ p hx hy Y]
  exact ch26_action_two_eval ψ w hψ _ _ _ _

omit [FiniteDimensional ℝ D] in
private theorem coordTensor_hv (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : M) {x : D} {y : E}
    (hx : x ∈ (CG).target) (hy : y ∈ (extChartAt IE p).target) (X : TG) (v : E) :
    coordTensor ψ w p (x,y) ![(ch26GroupCoordinateField (D := D) X x,0),(0,v)] =
      Form.eval₂ w.form ((extChartAt IE p).symm y) (ψ.fundamental X ((extChartAt IE p).symm y))
        (mfderiv IE IE (extChartAt IE p).symm y v) := by
  rw [coordTensor_eval,coordinates_horizontal ψ p hx hy X,coordinates_vertical ψ p hx hy v]
  exact ch26_action_two_eval ψ w hψ _ _ _ _

omit [FiniteDimensional ℝ D] in
private theorem center_good (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (p : M) :
    DifferentiableAt ℝ (coordTensor ψ w p) (CG 1,extChartAt IE p p) ∧
    extDeriv (coordTensor ψ w p) (CG 1,extChartAt IE p p) = 0 := by
  have hOpen := (ch26_extChartAt_target_open (D := D) (1 : G)).prod (base_chart_open (E := E) p)
  have hm : (CG 1,extChartAt IE p p) ∈ (CG).target ×ˢ (extChartAt IE p).target :=
    ⟨mem_extChartAt_target (1 : G),mem_extChartAt_target p⟩
  exact ⟨ch26_model_pullback_differentiable_at w.form w.isSymplectic.1 _ hOpen
    (coordAction_smoothOn ψ p) hm,
    ch26_model_pullback_extDeriv_zero w.form w.isSymplectic.1 w.isSymplectic.2.1 _ hOpen
      (coordAction_smoothOn ψ p) hm⟩

/-- The original orbit pullback has the actual closed Chevalley--Eilenberg
coefficient, not a postulated cocycle. -/
theorem ch26_original_orbit_signed_cocycle (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : M) (X Y Z : GroupLieAlgebra ID G) :
    -ch26OrbitCoefficient ψ w p ⁅X,Y⁆ Z + ch26OrbitCoefficient ψ w p ⁅X,Z⁆ Y -
      ch26OrbitCoefficient ψ w p ⁅Y,Z⁆ X = 0 := by
  let x := CG 1
  let y := extChartAt IE p p
  let B := coordTensor ψ w p
  let U := fun A : TG => ch26GroupCoordinateField A
  have hx : x ∈ (CG).target := mem_extChartAt_target (1 : G)
  have hy : y ∈ (extChartAt IE p).target := mem_extChartAt_target p
  have hy0 : (extChartAt IE p).symm y = p := (extChartAt IE p).left_inv (mem_extChartAt_source p)
  have eqat (A C : TG) : B (x,y) ![(U A x,0),(U C x,0)] = ch26OrbitCoefficient ψ w p A C :=
    (coordTensor_hh ψ w hψ p hx hy A C).trans (congrArg (fun pt => ch26OrbitCoefficient ψ w pt A C) hy0)
  have eqnear (A C : TG) : (fun t : D => B (t,y) ![(U A t,0),(U C t,0)]) =ᶠ[𝓝 x]
      fun _ => B (x,y) ![(U A x,0),(U C x,0)] := by
    filter_upwards [(ch26_extChartAt_target_open (D := D) (1 : G)).mem_nhds hx] with t ht
    rw [show B (t,y) ![(U A t,0),(U C t,0)] = _ from coordTensor_hh ψ w hψ p ht hy A C, hy0,eqat]
  obtain ⟨ha,hclosed⟩ := center_good ψ w p
  have e := ch26_closed_product_three_horizontal (U X) (U Y) (U Z) ha hclosed
    (ch26_group_coordinate_field_diff X) (ch26_group_coordinate_field_diff Y)
    (ch26_group_coordinate_field_diff Z) (eqnear Y Z) (eqnear X Z) (eqnear X Y)
  have bp (A C : GroupLieAlgebra ID G) : ch26ChartBracket (U A) (U C) x = U ⁅A,C⁆ x :=
    (ch26_group_coordinate_bracket A C).trans (ch26_group_coordinate_field_at_one ⁅A,C⁆).symm
  rw [bp,bp,bp] at e
  change -B (x,y) ![(U ⁅X,Y⁆ x,0),(U Z x,0)] + B (x,y) ![(U ⁅X,Z⁆ x,0),(U Y x,0)] -
    B (x,y) ![(U ⁅Y,Z⁆ x,0),(U X x,0)] = 0 at e
  rw [eqat,eqat,eqat] at e
  exact e

/-- The original action coefficient differentiates to contraction of the
original form by the actual bracket generator. Every coefficient is an
evaluation on the original (M), not a chart Hamiltonian supplied as input. -/
theorem ch26_original_orbit_bracket_differential (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (p : M) (X Y : GroupLieAlgebra ID G) (v : TangentSpace IE p) :
    mfderiv IE IR (fun q => ch26OrbitCoefficient ψ w q X Y) p v =
      Form.eval₂ w.form p (ψ.fundamental ⁅X,Y⁆ p) v := by
  let x := CG 1
  let c := extChartAt IE p
  let y := c p
  let B := coordTensor ψ w p
  let U := fun A : TG => ch26GroupCoordinateField A
  have hx : x ∈ (CG).target := mem_extChartAt_target (1 : G)
  have hy : y ∈ c.target := mem_extChartAt_target p
  have hc : c.symm y = p := c.left_inv (mem_extChartAt_source p)
  have hdc : mfderiv IE IE c.symm y v = v := base_chart_inverse_at_center (E := E) p v
  have eqat (A : TG) : B (x,y) ![(U A x,0),(0,v)] =
      Form.eval₂ w.form p (ψ.fundamental A p) v := by
    have h := coordTensor_hv ψ w hψ p hx hy A v
    change B (x,y) ![(U A x,0),(0,v)] =
      Form.eval₂ w.form (c.symm y) (ψ.fundamental A (c.symm y)) ((mfderiv IE IE c.symm y) v) at h
    rw [hdc,hc] at h
    exact h
  have eqnear (A : TG) : (fun t : D => B (t,y) ![(U A t,0),(0,v)]) =ᶠ[𝓝 x]
      fun _ => B (x,y) ![(U A x,0),(0,v)] := by
    filter_upwards [(ch26_extChartAt_target_open (D := D) (1 : G)).mem_nhds hx] with t ht
    have h := coordTensor_hv ψ w hψ p ht hy A v
    change B (t,y) ![(U A t,0),(0,v)] =
      Form.eval₂ w.form (c.symm y) (ψ.fundamental A (c.symm y)) ((mfderiv IE IE c.symm y) v) at h
    rw [hdc,hc] at h
    exact h.trans (eqat A).symm
  obtain ⟨ha,hclosed⟩ := center_good ψ w p
  have e := ch26_closed_product_two_horizontal_one_vertical (D := D) (E := E) (U X) (U Y) v ha hclosed
    (ch26_group_coordinate_field_diff X) (ch26_group_coordinate_field_diff Y) (eqnear Y) (eqnear X)
  have bp : ch26ChartBracket (U X) (U Y) x = U ⁅X,Y⁆ x :=
    (ch26_group_coordinate_bracket X Y).trans (ch26_group_coordinate_field_at_one ⁅X,Y⁆).symm
  rw [bp] at e
  change fderiv ℝ (fun t : E => B (x,t) ![(U X x,0),(U Y x,0)]) y v =
    B (x,y) ![(U ⁅X,Y⁆ x,0),(0,v)] at e
  rw [eqat] at e
  let C : M → ℝ := fun q => ch26OrbitCoefficient ψ w q X Y
  have eqvert : (fun t : E => B (x,t) ![(U X x,0),(U Y x,0)]) =ᶠ[𝓝 y] C ∘ c.symm := by
    filter_upwards [(base_chart_open (E := E) p).mem_nhds hy] with t ht
    exact coordTensor_hh ψ w hψ p hx ht X Y
  rw [eqvert.fderiv_eq] at e
  have hslice : DifferentiableAt ℝ (fun t : E => B (x,t) ![(U X x,0),(U Y x,0)]) y :=
    (ha.continuousAlternatingMap_apply_const (![ (U X x,0),(U Y x,0)] : Fin 2 → P)).comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y).differentiableAt
  have hg := (hslice.congr_of_eventuallyEq eqvert.symm).mdifferentiableAt
  have hid : (C ∘ c.symm) ∘ c =ᶠ[𝓝 p] C := by
    filter_upwards [extChartAt_source_mem_nhds (I := IE) p] with q hq
    change C (c.symm (c q)) = C q
    rw [c.left_inv hq]
  have hcDiff : MDifferentiableAt IE IE c p :=
    mdifferentiableAt_extChartAt (I := IE) (mem_chart_source E p)
  have hfinal := DFunLike.congr_fun
    ((hid.mfderiv_eq (I := IE) (I' := IR)).symm.trans (mfderiv_comp p hg hcDiff)) v
  change mfderiv IE IR C p v = mfderiv IE IR (C ∘ c.symm) y (mfderiv IE IE c p v) at hfinal
  have hi : mfderiv IE IE c p v = v :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := IE) (x := p)) v
  rw [hi,mfderiv_eq_fderiv] at hfinal
  exact hfinal.trans e

local notation "Bilin" => (D →L[ℝ] D →L[ℝ] ℝ)
local notation "IB" => 𝓘(ℝ,Bilin)

/-- The one native continuous bilinear form whose evaluations are the
original orbit coefficients. -/
def ch26ActualOrbitBilinear (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (p : M) : Bilin :=
  Ch22HW17.actualPullbackRealBilin (ch26AltTwoBilinear
    (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p))
    (show D →L[ℝ] E from mfderiv ID IE (fun g : G => ψ.action g p) 1)

omit [FiniteDimensional ℝ D] [LieGroup ID ∞ G] in
theorem ch26_actual_orbit_bilinear_eval (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (p : M) (u v : D) : ch26ActualOrbitBilinear ψ w p u v = ch26OrbitCoefficient ψ w p u v := by
  unfold ch26ActualOrbitBilinear
  rw [Ch22HW17.actualPullbackRealBilin_apply,ch26AltTwoBilinear_eval]
  rfl

omit [FiniteDimensional ℝ D] in
theorem ch26_actual_orbit_bilinear_smooth (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) : ContMDiff IE IB ∞ (ch26ActualOrbitBilinear ψ w) := by
  intro p
  let C := extChartAt IE p
  let x := CG 1
  let y := C p
  let F := coordAction ψ p
  let K := ch26ActualBilinearModel w.form F (ContinuousLinearMap.inl ℝ D E)
  have hx : x ∈ (CG).target := mem_extChartAt_target (1 : G)
  have hy : y ∈ C.target := mem_extChartAt_target p
  have hx0 : (CG).symm x = 1 := (CG).left_inv (mem_extChartAt_source (1 : G))
  have hunit : ψ.action 1 = id := funext ψ.one
  have hs : ContDiffAt ℝ ∞ K (x,y) :=
    ch26_bilinear_model_contDiffAt w.form w.isSymplectic.1 F _
      ((ch26_extChartAt_target_open (D := D) (1 : G)).prod (base_chart_open (E := E) p))
      (coordAction_smoothOn ψ p) ⟨hx,hy⟩
  have hslice : ContDiffAt ℝ ∞ (fun t : E => K (x,t)) y :=
    hs.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hEq : ch26ActualOrbitBilinear ψ w ∘ C.symm =ᶠ[𝓝 y] (fun t : E => K (x,t)) := by
    filter_upwards [(base_chart_open (E := E) p).mem_nhds hy] with t ht
    have hF : F (x,t) = C.symm t := by
      change ψ.action ((CG).symm x) (C.symm t) = C.symm t
      rw [hx0,ψ.one]
    have hvec (u : D) : mfderiv IP IE F (x,t) (u,0) = ψ.fundamental u (C.symm t) := by
      have h := coordinates_horizontal ψ p hx ht (show TG from u)
      rw [ch26_group_coordinate_field_at_one,hx0,hunit,mfderiv_id] at h
      exact h
    ext u v
    change ch26ActualOrbitBilinear ψ w (C.symm t) u v =
      ch26ActualBilinearModel w.form F (ContinuousLinearMap.inl ℝ D E) (x,t) u v
    rw [ch26_actual_orbit_bilinear_eval,ch26_bilinear_model_eval,hF]
    change ch26OrbitCoefficient ψ w (C.symm t) u v = Form.eval₂ w.form (C.symm t)
      (mfderiv IP IE F (x,t) (u,0)) (mfderiv IP IE F (x,t) (v,0))
    rw [hvec u,hvec v]
    rfl
  have hchart : ContMDiffAt IE IE ∞ C p := contMDiffAt_extChartAt
  have hnew := (hslice.congr_of_eventuallyEq hEq).contMDiffAt.comp p hchart
  apply hnew.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := IE) p] with q hq
  change ch26ActualOrbitBilinear ψ w q = ch26ActualOrbitBilinear ψ w (C.symm (C q))
  rw [C.left_inv hq]

#print axioms ch26_original_orbit_signed_cocycle
#print axioms ch26_actual_orbit_bilinear_smooth
#print axioms ch26_original_orbit_bracket_differential
end CannasHarness.Smooth.Ch26OrbitDescent
