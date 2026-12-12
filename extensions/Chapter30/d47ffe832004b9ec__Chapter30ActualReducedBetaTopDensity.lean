import CannasHarness.Chapter30ActualSignedLiouvilleTransition

/-! The actual smooth nondegenerate two-form on a native slice
has even rank. Its normalized top exterior power, evaluated in
one true Euclidean reparametrization of the native chart, has a
smooth positive absolute coefficient. The reference coordinates
carry the standard Euclidean volume, not an arbitrary Haar scale. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30ActualReducedBeta
open Ch30ActualTopWedge Ch30LiteralLiouville

variable {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace L] [ChartedSpace V L] [IsManifold 𝓘(ℝ,V) ∞ L]
local notation "IV" => 𝓘(ℝ,V)

/-- No even-rank assumption is supplied for the actual native
reduction. Skew transposition and the genuine nonzero determinant
exclude odd rank even when no Darboux chart has been constructed. -/
theorem actual_reduced_beta_model_even (β : SymplecticForm V L) (p : L) :
    ∃ m : ℕ,Module.finrank ℝ V=2*m := by
  let d := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j=>β.form p ![b i,b j]
  have hA : 0<A.det := actual_nondegenerate_alternating_two_form_coordinate_det_pos b (β.form p)
    (fun u h=>β.isSymplectic.2.2 p u h)
  have hs : A.transpose=-A := by
    ext i j
    exact actual_alternating_two_slots_swap (E:=V) (β.form p) (b i) (b j)
  have he : Even d := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hn := Matrix.det_transpose A
    rw [hs,Matrix.det_neg,Fintype.card_fin,ho.neg_one_pow,neg_one_mul] at hn
    linarith
  obtain ⟨m,hm⟩ := he
  exact ⟨m,by omega⟩

variable {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,EU)

/-- The actual chart inverse, with Euclidean coordinates put in
the model by the given continuous linear equivalence. -/
def actualBetaChartParam (e : EU≃L[ℝ]V) (p : L) : EU→L :=
  (chartAt V p).symm∘e

def actualBetaChartCoord (e : EU≃L[ℝ]V) (p : L) : L→EU :=
  e.symm∘chartAt V p

def actualBetaChartDomain (e : EU≃L[ℝ]V) (p : L) : Set EU :=
  e ⁻¹' (chartAt V p).target

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ L] in
theorem actual_beta_chart_domain_open (e : EU≃L[ℝ]V) (p : L) :
    IsOpen (actualBetaChartDomain e p) :=
  (chartAt V p).open_target.preimage e.continuous

omit [FiniteDimensional ℝ V] in
theorem actual_beta_chart_param_smooth (e : EU≃L[ℝ]V) (p : L)
    (y : EU) (hy : y∈actualBetaChartDomain e p) :
    ContMDiffAt IE IV ∞ (actualBetaChartParam e p) y :=
  (contMDiffOn_chart_symm.contMDiffAt ((chartAt V p).open_target.mem_nhds hy)).comp y
    e.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ L] in
theorem actual_beta_chart_param_injective (e : EU≃L[ℝ]V) (p : L) :
    InjOn (actualBetaChartParam e p) (actualBetaChartDomain e p) :=
  fun _ hy _ hz h=>e.injective ((chartAt V p).symm.injOn hy hz h)

/-- The actual signed `β^m/m!`, using the earlier exact
2^m m! alternatization rather than a replacement density. -/
def actualBetaParamSigned (β : SymplecticForm V L) (j : EU→L) (y : EU) : ℝ :=
  actualNormalizedTopExterior (actualPairedChartOrder m) (Form.pullback j β.form y).toAlternatingMap
    (actualLiouvilleOrderedBasis m)

def actualBetaChartSigned (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L) : EU→ℝ :=
  actualBetaParamSigned β (actualBetaChartParam e p)

def actualBetaChartDensity (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L) (y : EU) : ℝ :=
  |actualBetaChartSigned β e p y|

theorem actual_beta_chart_signed_frame (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L)
    (y : EU) (hy : y∈actualBetaChartDomain e p) :
    actualBetaChartSigned β e p y =
      actualNormalizedTopExterior (actualPairedChartOrder m) (Form.inChart β.form p (e y)).toAlternatingMap
        ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv) := by
  let c := chartAt V p
  have hi : MDifferentiableAt IV IV c.symm (e y) :=
    (mdifferentiable_chart (I:=IV) p).mdifferentiableAt_symm hy
  have hL : mfderiv IE IV (e : EU→V) y=e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact e.toContinuousLinearMap.hasFDerivAt.fderiv
  have hD : MDifferentiableAt IE IV (e : EU→V) y :=
    (e.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt (n:=∞)).mdifferentiableAt (by simp)
  have hC := mfderiv_comp y hi hD
  change mfderiv IE IV ((c.symm : V→L)∘e) y=
    ((mfderiv IV IV c.symm (e y) : V→L[ℝ]V)).comp (mfderiv IE IV (e:EU→V) y) at hC
  rw [hL] at hC
  have h : (Form.pullback (E:=EU) (actualBetaChartParam e p) β.form y).toAlternatingMap =
      (Form.inChart β.form p (e y)).toAlternatingMap.compLinearMap e.toLinearEquiv.toLinearMap := by
    ext v
    change β.form (c.symm (e y)) ((mfderiv IE IV ((c.symm : V→L)∘e) y)∘v)=
      β.form (c.symm (e y)) ((mfderiv IV IV c.symm (e y))∘(e∘v))
    rw [hC]
    rfl
  unfold actualBetaChartSigned actualBetaParamSigned
  rw [h,actual_normalized_top_exterior_pullback]
  rfl

theorem actual_beta_chart_density_sqrt_skew_det (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L)
    (y : EU) (hy : y∈actualBetaChartDomain e p) :
    let b := ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv).reindex (actualPairedChartOrder m).symm
    actualBetaChartDensity β e p y =
      Real.sqrt (Matrix.det (show Matrix (Fin m×Bool) (Fin m×Bool) ℝ from
        fun i j=>Form.inChart β.form p (e y) ![b i,b j])) := by
  let c := Form.inChart β.form p (e y)
  let b := ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv).reindex (actualPairedChartOrder m).symm
  let B := actualAlternatingTwoBilin c.toAlternatingMap
  have hb : (b : Fin m×Bool→V) =
      ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv : Fin (2*m)→V)∘actualPairedChartOrder m := by
    funext i
    simp only [b,Basis.reindex_apply,Equiv.symm_symm,Function.comp_apply]
  have hd : Module.finrank ℝ V=2*m := by
    rw [Module.finrank_eq_card_basis ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv),Fintype.card_fin]
  have hND := actual_original_symplectic_coordinate_alternating_nonDegenerate β p (e y) hy
  have h0 : ∀ u : V,(∀ v : V,B u v=0) → u=0 := hND
  unfold actualBetaChartDensity
  rw [actual_beta_chart_signed_frame β e p y hy]
  change |actualNormalizedPairedTopWedge B
    (((actualLiouvilleOrderedBasis m).map e.toLinearEquiv : Fin (2*m)→V)∘actualPairedChartOrder m)|=_
  rw [←hb]
  exact (actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge m hd B
    (actual_alternating_two_bilin_isAlt c.toAlternatingMap) h0 b).symm

theorem actual_beta_chart_density_positive (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L)
    (y : EU) (hy : y∈actualBetaChartDomain e p) :
    0<actualBetaChartDensity β e p y := by
  rw [actual_beta_chart_density_sqrt_skew_det β e p y hy]
  apply Real.sqrt_pos.2
  exact actual_nondegenerate_alternating_two_form_coordinate_det_pos _
    (Form.inChart β.form p (e y))
    (actual_original_symplectic_coordinate_alternating_nonDegenerate β p (e y) hy)

private theorem actual_real_finset_prod_smoothOn {ι : Type*} (s : Finset ι) {U : Set EU} {f : ι→EU→ℝ}
    (h : ∀ i∈s,ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x=>∏ i∈s,f i x) U := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using contDiffOn_const
  | cons i s hi IH =>
    simp only [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (IH fun j hj=>h j (Finset.mem_cons_of_mem hj))

theorem actual_beta_chart_signed_smoothOn (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L) :
    ContDiffOn ℝ ∞ (actualBetaChartSigned β e p) (actualBetaChartDomain e p) := by
  let v : Fin m×Bool→V :=
    ((actualLiouvilleOrderedBasis m).map e.toLinearEquiv)∘actualPairedChartOrder m
  let A : EU→V [⋀^Fin 2]→L[ℝ]ℝ := Form.inChart β.form p ∘ e
  let C : ℝ := (((2:ℝ)^(Fintype.card (Fin m))) * (Nat.factorial (Fintype.card (Fin m)) : ℝ))⁻¹
  have hA : ContDiffOn ℝ ∞ A (actualBetaChartDomain e p) :=
    (β.isSymplectic.1 p).comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz=>hz)
  let f (y : EU) := C * ∑ σ : Equiv.Perm (Fin m×Bool),((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin m,A y ![v (σ (i,false)),v (σ (i,true))]
  have hf : ContDiffOn ℝ ∞ f (actualBetaChartDomain e p) := by
    apply contDiffOn_const.mul
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply actual_real_finset_prod_smoothOn _
    intro i _
    let t : Fin 2→V := ![v (σ (i,false)),v (σ (i,true))]
    let ev : (V [⋀^Fin 2]→L[ℝ]ℝ)→L[ℝ]ℝ :=
      ⟨{ toFun := fun a=>a t, map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl },
        continuous_eval_const t⟩
    exact ev.contDiff.comp_contDiffOn hA
  refine hf.congr fun y hy=>?_ 
  rw [actual_beta_chart_signed_frame β e p y hy]
  change actualNormalizedPairedTopWedge (actualAlternatingTwoBilin (A y).toAlternatingMap) v=f y
  rw [actual_normalized_paired_top_wedge_sum]
  simp only [f,C,actual_alternating_two_bilin_apply,Units.smul_def,zsmul_eq_mul]
  rfl

theorem actual_beta_chart_density_smoothOn (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L) :
    ContDiffOn ℝ ∞ (actualBetaChartDensity β e p) (actualBetaChartDomain e p) := by
  let f := actualBetaChartSigned β e p
  intro y hy
  have hf := (actual_beta_chart_signed_smoothOn β e p).contDiffAt ((actual_beta_chart_domain_open e p).mem_nhds hy)
  have hn : f y≠0 := by
    intro h
    have hp := actual_beta_chart_density_positive β e p y hy
    change 0 < |f y| at hp
    rw [h,abs_zero] at hp
    exact (lt_irrefl _) hp
  have h (a : ℝ) (ha : a<f y) : ∀ᶠ z in 𝓝 y,a<f z :=
    continuousAt_const.eventually_lt hf.continuousAt ha
  by_cases hyf : 0<f y
  · apply ContDiffAt.contDiffWithinAt
    exact hf.congr_of_eventuallyEq ((h 0 hyf).mono fun z hz=>abs_of_pos hz)
  · have hneg : f y<0 := lt_of_le_of_ne (le_of_not_gt hyf) hn
    apply ContDiffAt.contDiffWithinAt
    have hh := hf.continuousAt.eventually_lt continuousAt_const hneg
    exact hf.neg.congr_of_eventuallyEq (hh.mono fun z hz=>abs_of_neg hz)

#print axioms actual_reduced_beta_model_even
#print axioms actual_beta_chart_signed_frame
#print axioms actual_beta_chart_density_sqrt_skew_det
#print axioms actual_beta_chart_density_positive
#print axioms actual_beta_chart_signed_smoothOn
#print axioms actual_beta_chart_density_smoothOn
end CannasHarness.Smooth.Ch30ActualReducedBeta
