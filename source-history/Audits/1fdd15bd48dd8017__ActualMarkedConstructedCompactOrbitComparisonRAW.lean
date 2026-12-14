import CannasHarness.Chapter30MarkedConstructedCompactOrbitComparison
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped ContDiff Manifold Topology

private abbrev G := Equiv.Perm (Fin 2)
private abbrev L := Fin 1 → ℝ
private abbrev X := ℝ × ℝ
private abbrev Y := ℝ × L
private abbrev ΩX := X [⋀^Fin 2]→L[ℝ] ℝ
private abbrev ΩY := Y [⋀^Fin 2]→L[ℝ] ℝ

local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

private def sgn (g : G) : ℝ := (↑(↑(Equiv.Perm.sign g) : ℤ) : ℝ)

private def sg (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : G →* V ≃L[ℝ] V :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := V)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sg_apply (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : G) (v : V) : sg V g v = sgn g • v := rfl

private theorem sgn_cases (g : G) : sgn g = 1 ∨ sgn g = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h
  · exact Or.inl (by simp [sgn,h])
  · exact Or.inr (by simp [sgn,h])

private def flip : G := Equiv.swap (0 : Fin 2) 1

private theorem sgn_flip : sgn flip = -1 := by
  rw [sgn,flip,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sg_cont : Continuous (fun q : G × ℝ => sg ℝ q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr fun g => (sg ℝ g).continuous

local notation "RX" => (splitLinearRepresentation (sg ℝ) (sg ℝ))
local notation "RY" => (splitLinearRepresentation (sg ℝ) (sg L))

private theorem phaseX (g : G) (p : X) : RX g p = sgn g • p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem phaseY (g : G) (q : Y) : RY g q = sgn g • q := by
  rw [splitLinearRepresentation_apply]
  rfl

private def line : L ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)
private def aLin : X ≃L[ℝ] Y :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.neg ℝ).trans line.symm)
private def A (_ : ℝ) : X ≃L[ℝ] Y := aLin

private theorem aLin_mark (x : ℝ) : aLin (x,0) = (x,0) := by
  change (x, line.symm (-0)) = (x,0)
  simp

private theorem jet_eq_linear (p : X) : markedAffineJet A p = aLin p := by
  change (p.1,(0:L))+aLin (0,p.2) = aLin p
  rw [← aLin_mark,← map_add]
  exact congrArg aLin (Prod.ext (add_zero p.1) (zero_add p.2))

private theorem aLin_snd (p : X) : line (aLin p).2 = -p.2 := by
  change line (line.symm (-p.2)) = -p.2
  exact line.apply_symm_apply _

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def area : ΩX := markedExteriorOne (fun p : X => seed p) 0

private theorem area_slots (u v : X) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private def B (_ : X) : ΩX := area
private def C (q : Y) : ΩY :=
  (1+(line q.2)^2) • (area.compContinuousLinearMap (aLin.symm : Y →L[ℝ] X))

private theorem C_smooth : ContDiff ℝ ∞ C := by
  have h : ContDiff ℝ ∞ (fun q : Y => line q.2) :=
    (line : L →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (contDiff_const.add (h.pow 2)).smul contDiff_const

private theorem C_slots (q u v : Y) :
    C q ![u,v] = (1+(line q.2)^2) *
      ((aLin.symm u).1*(aLin.symm v).2-(aLin.symm v).1*(aLin.symm u).2) := by
  rw [C,ContinuousAlternatingMap.smul_apply]
  change (1+(line q.2)^2) * area ((aLin.symm : Y → X) ∘ ![u,v]) = _
  have hw : (aLin.symm : Y → X) ∘ ![u,v] = ![aLin.symm u,aLin.symm v] := by
    funext i
    fin_cases i <;> rfl
  rw [hw,area_slots]

private theorem dimX : Module.finrank ℝ X = 2 := by
  norm_num [Module.finrank_prod,Module.finrank_self]

private theorem three_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 2) (t : V [⋀^Fin 3]→L[ℝ] ℝ) : t = 0 := by
  ext w
  have hW : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [hd] at hh
    norm_num at hh
  exact t.toAlternatingMap.map_linearDependent w hW

private theorem B_nd (p : X) : markedTwoLeftNondegenerate (B p) := by
  intro u hu
  have hx := hu ((0:ℝ),1)
  have hy := hu ((1:ℝ),0)
  rw [B,area_slots] at hx hy
  apply Prod.ext
  · simpa using hx
  · simpa using hy

private theorem B_invariant (g : G) (p u v : X) :
    B (RX g p) ![RX g u,RX g v] = B p ![u,v] := by
  rcases sgn_cases g with h|h <;> simp [B,area_slots,phaseX,h]

private theorem C_invariant (g : G) (q u v : Y) :
    C (RY g q) ![RY g u,RY g v] = C q ![u,v] := by
  rcases sgn_cases g with h|h <;> simp [C_slots,phaseY,h]

private theorem pair_on_mark (y : ℝ) :
    (C (y,(0:L))).compContinuousLinearMap (A y : X →L[ℝ] Y) = B (y,0) := by
  ext w
  change C (y,(0:L)) ((aLin : X → Y) ∘ w) = area w
  have hw : (aLin.symm : Y → X) ∘ ((aLin : X → Y) ∘ w) = w := by
    funext i
    exact aLin.symm_apply_apply (w i)
  rw [C,ContinuousAlternatingMap.smul_apply]
  change (1+(line 0)^2)*area ((aLin.symm : Y → X) ∘ ((aLin : X → Y) ∘ w)) = area w
  rw [hw,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,one_mul]

private def U : Set ℝ := Ioo (-2) 2
private def S₀ : Set X := (Prod.fst : X → ℝ) ⁻¹' Ioo (-2) 3
private def S₁ : Set Y := (fun q => |line q.2|) ⁻¹' Iio (1/2)
private def K₀ : Set X := markedSplitOrbit (sg ℝ) (sg ℝ) 1
private def K₁ : Set Y := markedSplitOrbit (sg ℝ) (sg L) 1

private theorem hBase (g : G) : sg ℝ g 1 ∈ U := by
  rcases sgn_cases g with h|h <;> norm_num [U,sg_apply,h,smul_eq_mul]

private theorem KS₀ : K₀ ⊆ S₀ := by
  rintro _ ⟨g,rfl⟩
  change (RX g ((1:ℝ),0)).1 ∈ Ioo (-2:ℝ) 3
  rcases sgn_cases g with h|h <;> norm_num [phaseX,h]

private theorem KS₁ : K₁ ⊆ S₁ := by
  rintro _ ⟨g,rfl⟩
  change |line (RY g ((1:ℝ),0)).2| < 1/2
  rw [splitLinearRepresentation_apply,map_zero,map_zero,abs_zero]
  norm_num

private theorem xplus : ((1:ℝ),0) ∈ K₀ :=
  ⟨1,by
    change RX 1 ((1:ℝ),0) = (1,0)
    exact congrArg (fun L' : X ≃L[ℝ] X => L' (1,0)) (map_one RX)⟩

private theorem xminus : ((-1:ℝ),0) ∈ K₀ :=
  ⟨flip,by
    change RX flip ((1:ℝ),0) = (-1,0)
    simp [phaseX,sgn_flip]⟩

private theorem yminus : ((-1:ℝ),(0:L)) ∈ K₁ :=
  ⟨flip,by
    change RY flip ((1:ℝ),0) = (-1,0)
    simp [phaseY,sgn_flip]⟩

private theorem actual_data :
    ∃ (a : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
      (d : OpenPartialHomeomorph X Y),
      MarkedConstructedCompactOrbitComparison (sg ℝ) (sg ℝ) (sg L) A U S₀ S₁ 1 B C a Φ d := by
  have hA : ContDiffOn ℝ ∞ (fun x => (A x : X →L[ℝ] Y)) U := by
    change ContDiffOn ℝ ∞ (fun _ : ℝ => (aLin : X →L[ℝ] Y)) U
    exact contDiffOn_const
  have hCov (g : G) (y : ℝ) (w : X) : A (sg ℝ g y) (RX g w) = RY g (A y w) := by
    rw [phaseX,phaseY]
    exact aLin.map_smul (sgn g) w
  have hdY : Module.finrank ℝ Y = 2 := aLin.symm.toLinearEquiv.finrank_eq.trans dimX
  have hS₀ : IsOpen S₀ := isOpen_Ioo.preimage continuous_fst
  have hS₁ : IsOpen S₁ := isOpen_Iio.preimage (continuous_abs.comp (line.continuous.comp continuous_snd))
  exact exists_marked_compact_orbit_symplectic_comparison_of_closed_split_forms
    (sg ℝ) (sg ℝ) (sg L) A isOpen_Ioo hA (fun y _ => aLin_mark)
    sg_cont sg_cont (fun g y _ _ w => hCov g y w) hBase hS₀ hS₁ KS₀ KS₁
    B C contDiffOn_const C_smooth.contDiffOn
    (fun p _ => three_zero dimX (markedExteriorTwo B p)) (fun q _ => three_zero hdY (markedExteriorTwo C q))
    (fun g p _ _ => B_invariant g p) (fun g q _ _ => C_invariant g q)
    (fun y _ _ _ => pair_on_mark y) (fun y _ _ => B_nd (y,0))

-- Directly test the same original affine map and selected correction
-- between the actual opens, including both real symplectic pullbacks.
example :
    ∃ (a : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
      (d : OpenPartialHomeomorph X Y),
      (a : X → Y) = markedAffineJet A ∧ (d : X → Y) = a ∘ Φ ∧
      K₀ ⊆ d.source ∧ K₁ ⊆ d.target ∧ d '' K₀ = K₁ ∧ d.symm '' K₁ = K₀ ∧
      d.source ⊆ ((Prod.fst : X → ℝ) ⁻¹' U) ∩ S₀ ∧ d.target ⊆ S₁ ∧
      EqOn (markedTwoPullback d C) B d.source ∧ EqOn (markedTwoPullback d.symm B) C d.target ∧
      ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y) (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞,
        ψ.toEquiv = d.toHomeomorphSourceTarget.toEquiv := by
  obtain ⟨a,Φ,d,H⟩ := actual_data
  obtain ⟨ψ,hψ,_,_⟩ := H.comparison.nativeOpenDiffeomorph
  exact ⟨a,Φ,d,H.affine.actualMap,H.comparison.forward_eq,H.sourceOrbit,H.targetOrbit,
    H.orbitImage,H.inverseOrbitImage,H.sourceInOriginal,H.targetInOriginal,H.comparison.forwardPullback,
    H.comparison.reversePullback,ψ,hψ⟩

-- The compact action really moves the original representative, while
-- the full marked negative normal jet and its inverse are retained.
example :
    ∃ d : OpenPartialHomeomorph X Y,
      ((1:ℝ),0) ∈ d.source ∧ ((-1:ℝ),0) ∈ d.source ∧ ((-1:ℝ),(0:L)) ∈ d.target ∧
      d ((-1:ℝ),0) = -d ((1:ℝ),0) ∧
      fderiv ℝ d ((-1:ℝ),0) ((0:ℝ),1) = (0,line.symm (-1)) ∧
      fderiv ℝ d.symm ((-1:ℝ),(0:L)) (0,line.symm (-1)) = (0,1) := by
  obtain ⟨_,_,d,H⟩ := actual_data
  have hPosMark := H.sourceOrbit xplus
  have hNegMark := H.sourceOrbit xminus
  have hyNegMark := H.targetOrbit yminus
  refine ⟨d,hPosMark,hNegMark,hyNegMark,?_,?_,?_⟩
  · have h := (H.comparison.phase flip).2.2.1 ((1:ℝ),0) hPosMark
    simpa [phaseX,phaseY,sgn_flip] using h
  · rw [(H.comparison.markedForward (-1) hNegMark).2.fderiv]
    rfl
  · rw [(H.comparison.markedReverse (-1) hyNegMark).2.fderiv]
    exact aLin.symm_apply_apply ((0:ℝ),1)

-- The Moser correction is necessary for the original C: on any
-- produced open around (1,0), the raw affine f pulls C back to
-- (1+n²) B, not B. This is tested on the actual returned source.
private theorem actual_correction_not_affine {d : OpenPartialHomeomorph X Y}
    (hMark : ((1:ℝ),0) ∈ d.source)
    (hPull : EqOn (markedTwoPullback d C) B d.source) :
    ¬ EqOn d (markedAffineJet A) d.source := by
  intro hSame
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp d.open_source ((1:ℝ),0) hMark
  let p : X := (1,ε/2)
  have hp : p ∈ d.source := by
    apply hεS
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist (1:ℝ) 1) (dist (ε/2) 0) < ε
    rw [dist_self,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε),max_eq_right (half_pos hε).le]
    exact half_lt_self hε
  have hNear : d =ᶠ[𝓝 p] aLin := by
    filter_upwards [d.open_source.mem_nhds hp] with z hz
    exact (hSame hz).trans (jet_eq_linear z)
  have hD := aLin.hasFDerivAt.congr_of_eventuallyEq hNear
  have hw : (aLin : X → Y) ∘ ![((1:ℝ),0),((0:ℝ),1)] =
      ![aLin ((1:ℝ),0),aLin ((0:ℝ),1)] := by
    funext i
    fin_cases i <;> rfl
  have hh := congrArg (fun t : ΩX => t ![((1:ℝ),0),((0:ℝ),1)]) (hPull hp)
  rw [markedTwoPullback,hD.fderiv] at hh
  change C (d p) ((aLin : X → Y) ∘ ![((1:ℝ),0),((0:ℝ),1)]) = area ![((1:ℝ),0),((0:ℝ),1)] at hh
  rw [(hSame hp).trans (jet_eq_linear p),hw,C_slots,area_slots,aLin_snd] at hh
  simp only [aLin.symm_apply_apply,neg_sq] at hh
  norm_num at hh
  exact (ne_of_gt (show 0 < p.2 from half_pos hε)) hh

example :
    ∃ d : OpenPartialHomeomorph X Y, ((1:ℝ),0) ∈ d.source ∧
      EqOn (markedTwoPullback d C) B d.source ∧ ¬ EqOn d (markedAffineJet A) d.source := by
  obtain ⟨_,_,d,H⟩ := actual_data
  exact ⟨d,H.sourceOrbit xplus,H.comparison.forwardPullback,
    actual_correction_not_affine (H.sourceOrbit xplus) H.comparison.forwardPullback⟩

#print axioms marked_constructed_comparison_preserves_original_orbits
#print axioms exists_marked_compact_orbit_symplectic_comparison_of_closed_split_forms
#print axioms actual_data
#print axioms actual_correction_not_affine
end Cannas.ActualCoisotropicAffine
