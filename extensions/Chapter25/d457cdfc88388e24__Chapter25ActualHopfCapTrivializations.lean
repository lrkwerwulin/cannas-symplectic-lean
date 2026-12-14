import CannasHarness.Chapter25ActualHopfRoundProjection

/-! The literal two cap trivializations of the original Hopf projection.
These are actual local topological principal products, not a claim about an
uninstalled smooth atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter25ActualHopfCapTrivializations
open Set Topology
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24WeightedNegativeLevelSlice Chapter25ActualHopfRoundProjection

def baseComplex (b : HopfS2) : ℂ := ⟨b.val 0,b.val 1⟩
def baseHeight (b : HopfS2) : ℝ := b.val 2
def capSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def cap (i : Fin 2) : Set HopfS2 := {b | 0 < 1 + capSign i * baseHeight b}
abbrev UnitPhase := {u : ℂ // ‖u‖ = 1}
abbrev CapTotal (i : Fin 2) := {z : HopfS3 // actualHopfRound z ∈ cap i}

private theorem fin2_either (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

private theorem baseCoordinates_continuous (i : Fin 3) : Continuous fun b : HopfS2 => b.val i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val

private theorem baseHeight_continuous : Continuous baseHeight :=
  baseCoordinates_continuous 2

private theorem baseComplex_continuous : Continuous baseComplex := by
  have he : baseComplex = (fun b : HopfS2 => (b.val 0 : ℂ) + (b.val 1 : ℂ)*Complex.I) := by
    funext b
    apply Complex.ext <;> simp [baseComplex]
  rw [he]
  exact (Complex.continuous_ofReal.comp (baseCoordinates_continuous 0)).add
    ((Complex.continuous_ofReal.comp (baseCoordinates_continuous 1)).mul continuous_const)

theorem actualCaps_open (i : Fin 2) : IsOpen (cap i) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul baseHeight_continuous))

theorem actualCaps_cover (b : HopfS2) : b ∈ cap 0 ∨ b ∈ cap 1 := by
  simp [cap,capSign]
  by_cases h : 0 < 1 + baseHeight b
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem actualCapTotal_open (i : Fin 2) : IsOpen (actualHopfRound ⁻¹' cap i) :=
  (actualCaps_open i).preimage actualHopfRound_continuous

private theorem capSign_sq (i : Fin 2) : capSign i ^ 2 = 1 := by
  by_cases hi : i = 0 <;> simp [capSign,hi]

private theorem round_coordinates_reconstruct (b : HopfS2) :
    roundCoord (baseComplex b) (baseHeight b) = b.val := by
  ext j
  fin_cases j <;> rfl

theorem original_round_radius (b : HopfS2) :
    Complex.normSq (baseComplex b) + baseHeight b ^ 2 = 1 := by
  have hb := b.property
  rw [Metric.mem_sphere,dist_zero_right] at hb
  rw [← roundCoord_norm,round_coordinates_reconstruct,hb,one_pow]

theorem original_cap_pivot_energy (i : Fin 2) (z : HopfS3) :
    1 + capSign i * baseHeight (actualHopfRound z) = 2 * Complex.normSq (z.val i) := by
  change 1 + capSign i * hopfHeight z = 2 * Complex.normSq (z.val i)
  obtain h | h := fin2_either i
  · subst i
    simp [capSign,hopfHeight]
    linarith [hopfSphere_unit z]
  · subst i
    simp [capSign,hopfHeight]
    linarith [hopfSphere_unit z]

theorem actualCapTotal_pivot_iff (i : Fin 2) (z : HopfS3) :
    actualHopfRound z ∈ cap i ↔ z.val i ≠ 0 := by
  change (0 < 1 + capSign i * baseHeight (actualHopfRound z)) ↔ _
  rw [original_cap_pivot_energy, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
    Complex.normSq_pos]

def capRadius (i : Fin 2) (b : HopfS2) : ℝ := Real.sqrt ((1 + capSign i * baseHeight b) / 2)
def capNumerator (i : Fin 2) (b : HopfS2) : ℂ :=
  if i = 0 then star (baseComplex b) else baseComplex b
def capOff (i : Fin 2) (b : HopfS2) : ℂ := capNumerator i b / (2 * (capRadius i b : ℂ))
def capVector (i : Fin 2) (b : HopfS2) : Fin 2 → ℂ :=
  if i = 0 then ![(capRadius i b : ℂ),capOff i b] else ![capOff i b,(capRadius i b : ℂ)]

theorem capRadius_pos (i : Fin 2) (b : cap i) : 0 < capRadius i b.val :=
  Real.sqrt_pos.2 (div_pos b.property (by norm_num))

private theorem capRadius_sq (i : Fin 2) (b : cap i) :
    Complex.normSq (capRadius i b.val : ℂ) = (1+capSign i*baseHeight b.val)/2 := by
  rw [Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_of_nonneg (capRadius_pos i b).le,capRadius,
    Real.sq_sqrt (div_nonneg b.property.le (by norm_num))]

private theorem capOff_sq (i : Fin 2) (b : cap i) :
    Complex.normSq (capOff i b.val) = (1-capSign i*baseHeight b.val)/2 := by
  have hc : Complex.normSq (capNumerator i b.val) = Complex.normSq (baseComplex b.val) := by
    by_cases hi : i = 0 <;> simp [capNumerator,hi]
  have hd : (2 : ℝ)*2*((1+capSign i*baseHeight b.val)/2) ≠ 0 := by
    exact (mul_pos (by norm_num) (div_pos b.property (by norm_num))).ne'
  rw [capOff,Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofNat,capRadius_sq i b,hc,
    div_eq_iff hd]
  rw [show (1-capSign i*baseHeight b.val)/2*(2*2*((1+capSign i*baseHeight b.val)/2)) =
      1 - (capSign i*baseHeight b.val)^2 by ring, mul_pow,capSign_sq,one_mul]
  linarith [original_round_radius b.val]

def actualCapSection (i : Fin 2) (b : cap i) : HopfS3 := by
  have h : Complex.normSq (capRadius i b.val : ℂ) + Complex.normSq (capOff i b.val) = 1 := by
    rw [capRadius_sq i b,capOff_sq i b]
    ring
  refine ⟨capVector i b.val,?_⟩
  change capVector i b.val ∈ {z : Fin 2 → ℂ | momentValue unitWeights z = unitLevel}
  rw [original_unitSphere_eq]
  by_cases hi : i = 0
  · exact (show Complex.normSq ((capVector i b.val) 0) + Complex.normSq ((capVector i b.val) 1) = 1 by
      simpa [capVector,hi] using h)
  · exact (show Complex.normSq ((capVector i b.val) 0) + Complex.normSq ((capVector i b.val) 1) = 1 by
      simpa [capVector,hi,add_comm] using h)

theorem actualCapSection_pivot (i : Fin 2) (b : cap i) :
    (actualCapSection i b).val i = (capRadius i b.val : ℂ) := by
  change capVector i b.val i = _
  obtain h | h := fin2_either i
  · subst i; simp [capVector]
  · subst i; simp [capVector]

/-- The data on both base caps are actual sections of the very same rounded
Hopf projection established earlier, with the positive chosen pivot. -/
theorem actualCapSection_projection (i : Fin 2) (b : cap i) :
    actualHopfRound (actualCapSection i b) = b.val := by
  have hr : (capRadius i b.val : ℂ) ≠ 0 := by exact_mod_cast (capRadius_pos i b).ne'
  have hstar : star (capRadius i b.val : ℂ) = (capRadius i b.val : ℂ) := by
    simp
  have hC : hopfC (actualCapSection i b) = baseComplex b.val := by
    by_cases hi : i = 0
    · change 2 * (capVector i b.val 0 * star (capVector i b.val 1)) = _
      simp only [capVector,if_pos hi,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [capOff,capNumerator,if_pos hi,star_div₀,star_star,star_mul,hstar]
      have htwo : star (2 : ℂ) = 2 := by norm_num [Complex.star_def]
      rw [htwo]
      field_simp [hr]
    · change 2 * (capVector i b.val 0 * star (capVector i b.val 1)) = _
      simp only [capVector,if_neg hi,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [capOff,capNumerator,if_neg hi,hstar]
      field_simp [hr]
  have hH : hopfHeight (actualCapSection i b) = baseHeight b.val := by
    change Complex.normSq (capVector i b.val 0) - Complex.normSq (capVector i b.val 1) = _
    by_cases hi : i = 0
    · simp only [capVector,if_pos hi,Matrix.cons_val_zero,Matrix.cons_val_one,
        capRadius_sq i b,capOff_sq i b]
      have hs : capSign i = 1 := if_pos hi
      rw [hs]
      ring
    · simp only [capVector,if_neg hi,Matrix.cons_val_zero,Matrix.cons_val_one,
        capRadius_sq i b,capOff_sq i b]
      have hs : capSign i = -1 := if_neg hi
      rw [hs]
      ring
  apply Subtype.ext
  change roundCoord (hopfC (actualCapSection i b)) (hopfHeight (actualCapSection i b)) = b.val.val
  rw [hC,hH,round_coordinates_reconstruct]

private theorem continuous_capRadius (i : Fin 2) : Continuous (capRadius i) :=
  Real.continuous_sqrt.comp ((continuous_const.add
    (continuous_const.mul baseHeight_continuous)).div_const _)

theorem actualCapSection_continuous (i : Fin 2) : Continuous (actualCapSection i) := by
  have hR : Continuous (fun b : cap i => (capRadius i b.val : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_capRadius i)).comp continuous_subtype_val
  have hd : Continuous (fun b : cap i => baseComplex b.val) :=
    baseComplex_continuous.comp continuous_subtype_val
  have hc : Continuous (fun b : cap i => capNumerator i b.val) := by
    by_cases hi : i = 0
    · have hs : Continuous (fun b : cap i => star (baseComplex b.val)) := continuous_star.comp hd
      simpa only [capNumerator,if_pos hi] using hs
    · simpa only [capNumerator,if_neg hi] using hd
  have ho : Continuous (fun b : cap i => capOff i b.val) :=
    hc.div (continuous_const.mul hR) (fun b => mul_ne_zero (by norm_num)
      (by exact_mod_cast (capRadius_pos i b).ne'))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases hi : i = 0
  · fin_cases j
    · change Continuous (fun b : cap i => capVector i b.val 0)
      simpa [capVector,hi] using hR
    · change Continuous (fun b : cap i => capVector i b.val 1)
      simpa [capVector,hi] using ho
  · fin_cases j
    · change Continuous (fun b : cap i => capVector i b.val 0)
      simpa [capVector,hi] using ho
    · change Continuous (fun b : cap i => capVector i b.val 1)
      simpa [capVector,hi] using hR

def capProjection (i : Fin 2) (z : CapTotal i) : cap i :=
  ⟨actualHopfRound z.val,z.property⟩

def capUnitPhase (i : Fin 2) (z : CapTotal i) : UnitPhase := by
  let c := z.val.val i
  have hn : c ≠ 0 := (actualCapTotal_pivot_iff i z.val).1 z.property
  refine ⟨c/(‖c‖ : ℂ),?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg c),
    div_self (norm_ne_zero_iff.mpr hn)]

def unitPhaseScale (u : UnitPhase) (z : HopfS3) : HopfS3 := by
  have hu : Complex.normSq u.val = 1 := by rw [Complex.normSq_eq_norm_sq,u.property,one_pow]
  refine ⟨fun j => u.val*z.val j,?_⟩
  change (fun j => u.val*z.val j) ∈ {v : Fin 2 → ℂ | momentValue unitWeights v = unitLevel}
  rw [original_unitSphere_eq]
  change Complex.normSq (u.val*z.val 0) + Complex.normSq (u.val*z.val 1) = 1
  simp only [Complex.normSq_mul,hu,one_mul]
  exact hopfSphere_unit z

private theorem actualPhase_exists (u : UnitPhase) :
    ∃ g : RadianGroup, circlePhase (Multiplicative.toAdd g) = u.val := by
  refine ⟨Multiplicative.ofAdd ((u.val.arg : ℝ) : Radian),?_⟩
  change circlePhase ((u.val.arg : ℝ) : Radian) = u.val
  rw [circlePhase_cast]
  simpa only [u.property,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u.val

theorem original_scale_hopf_fiber (u : UnitPhase) (z : HopfS3) :
    actualHopfRound (unitPhaseScale u z) = actualHopfRound z := by
  obtain ⟨g,hg⟩ := actualPhase_exists u
  apply (actualHopfRound_fibers _ _).2
  refine ⟨g,Subtype.ext (funext fun j => ?_)⟩
  rw [rotate_coordinate,hg]
  rfl

private theorem same_base_and_pivot (i : Fin 2) (z w : HopfS3)
    (hw : actualHopfRound w ∈ cap i) (hb : actualHopfRound z = actualHopfRound w)
    (hcoord : z.val i = w.val i) : z = w := by
  obtain ⟨g,hg⟩ := (actualHopfRound_fibers _ _).1 hb
  have h := congrArg (fun v : HopfS3 => v.val i) hg
  change (rotate g w).val i = z.val i at h
  rw [rotate_coordinate,hcoord] at h
  have he : circlePhase (Multiplicative.toAdd g) * w.val i = 1 * w.val i := by
    rwa [one_mul]
  have hphase := mul_right_cancel₀ ((actualCapTotal_pivot_iff i w).1 hw) he
  apply Subtype.ext
  funext j
  rw [← hg,rotate_coordinate,hphase,one_mul]

private theorem original_capRadius_pullback (i : Fin 2) (z : HopfS3) :
    capRadius i (actualHopfRound z) = ‖z.val i‖ := by
  rw [capRadius,original_cap_pivot_energy,show (2 : ℝ)*Complex.normSq (z.val i)/2 =
      Complex.normSq (z.val i) by ring,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def capTrivForward (i : Fin 2) (z : CapTotal i) : cap i × UnitPhase :=
  (capProjection i z,capUnitPhase i z)

def capTrivBackward (i : Fin 2) (b : cap i × UnitPhase) : CapTotal i :=
  ⟨unitPhaseScale b.2 (actualCapSection i b.1), by
    rw [original_scale_hopf_fiber,actualCapSection_projection]
    exact b.1.property⟩

private theorem capTriv_left_inv (i : Fin 2) (z : CapTotal i) :
    capTrivBackward i (capTrivForward i z) = z := by
  apply Subtype.ext
  apply same_base_and_pivot i _ _ z.property
  · change actualHopfRound (unitPhaseScale (capUnitPhase i z)
      (actualCapSection i (capProjection i z))) = actualHopfRound z.val
    rw [original_scale_hopf_fiber,actualCapSection_projection]
    rfl
  · change (z.val.val i/(‖z.val.val i‖:ℂ)) *
      (actualCapSection i (capProjection i z)).val i = _
    rw [actualCapSection_pivot]
    change (z.val.val i/(‖z.val.val i‖:ℂ)) * (capRadius i (actualHopfRound z.val) : ℂ) = _
    rw [original_capRadius_pullback]
    have hn : ‖z.val.val i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((actualCapTotal_pivot_iff i z.val).1 z.property)
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)

private theorem capTriv_right_inv (i : Fin 2) (w : cap i × UnitPhase) :
    capTrivForward i (capTrivBackward i w) = w := by
  apply Prod.ext
  · apply Subtype.ext
    change actualHopfRound (unitPhaseScale w.2 (actualCapSection i w.1)) = w.1.val
    rw [original_scale_hopf_fiber,actualCapSection_projection]
  · apply Subtype.ext
    let a := (capTrivBackward i w).val.val i
    have ha : a = w.2.val * (capRadius i w.1.val : ℂ) := by
      change w.2.val * (actualCapSection i w.1).val i = _
      rw [actualCapSection_pivot]
    change a/(‖a‖:ℂ) = w.2.val
    rw [ha,norm_mul,w.2.property,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (capRadius_pos i w.1).le]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast (capRadius_pos i w.1).ne')

private theorem cap_coord_cont (i j : Fin 2) : Continuous (fun z : CapTotal i => z.val.val j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)

private theorem capTrivForward_cont (i : Fin 2) : Continuous (capTrivForward i) := by
  have hp : Continuous (capProjection i) :=
    (actualHopfRound_continuous.comp continuous_subtype_val).subtype_mk _
  have hu : Continuous (capUnitPhase i) := by
    apply Continuous.subtype_mk
    exact (cap_coord_cont i i).div (Complex.continuous_ofReal.comp (cap_coord_cont i i).norm) (fun z => by
      have hn : ‖z.val.val i‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((actualCapTotal_pivot_iff i z.val).1 z.property)
      exact_mod_cast hn)
  exact hp.prodMk hu

private theorem capTrivBackward_cont (i : Fin 2) : Continuous (capTrivBackward i) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have h : Continuous (fun w : cap i × UnitPhase => (actualCapSection i w.1).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp ((actualCapSection_continuous i).comp continuous_fst))
  exact (continuous_subtype_val.comp continuous_snd).mul h

/-- Actual local product over either of the two literal open round caps.
The first coordinate is precisely the original Hopf projection. -/
def actualCapTrivialization (i : Fin 2) : CapTotal i ≃ₜ (cap i × UnitPhase) :=
  ⟨⟨capTrivForward i,capTrivBackward i,capTriv_left_inv i,capTriv_right_inv i⟩,
    capTrivForward_cont i,capTrivBackward_cont i⟩

theorem actualCapTrivialization_over_base (i : Fin 2) (z : CapTotal i) :
    (actualCapTrivialization i z).1.val = actualHopfRound z.val := rfl

theorem actualCapTrivialization_phase (i : Fin 2) (z : CapTotal i) :
    (actualCapTrivialization i z).2.val = z.val.val i/(‖z.val.val i‖ : ℂ) := rfl

def rotateCap (i : Fin 2) (g : RadianGroup) (z : CapTotal i) : CapTotal i :=
  ⟨rotate g z.val, by rw [actualHopfRound_rotation]; exact z.property⟩

/-- Equivariance is with the original diagonal action on the original sphere,
and literal unit phase multiplication on each product fiber. -/
theorem actualCapTrivialization_action (i : Fin 2) (g : RadianGroup) (z : CapTotal i) :
    (actualCapTrivialization i (rotateCap i g z)).1 = (actualCapTrivialization i z).1 ∧
    (actualCapTrivialization i (rotateCap i g z)).2.val =
      circlePhase (Multiplicative.toAdd g) * (actualCapTrivialization i z).2.val := by
  constructor
  · exact Subtype.ext (actualHopfRound_rotation g z.val)
  · rw [actualCapTrivialization_phase,actualCapTrivialization_phase]
    change (rotate g z.val).val i/(‖(rotate g z.val).val i‖:ℂ) =
      circlePhase (Multiplicative.toAdd g)*(z.val.val i/(‖z.val.val i‖:ℂ))
    rw [rotate_coordinate,norm_mul,norm_circlePhase,one_mul,mul_div_assoc]

#print axioms actualCaps_open
#print axioms actualCaps_cover
#print axioms actualCapTotal_pivot_iff
#print axioms actualCapSection
#print axioms actualCapSection_projection
#print axioms actualCapSection_continuous
#print axioms original_scale_hopf_fiber
#print axioms actualCapTrivialization
#print axioms actualCapTrivialization_over_base
#print axioms actualCapTrivialization_phase
#print axioms actualCapTrivialization_action
end CannasHarness.Chapter25ActualHopfCapTrivializations
