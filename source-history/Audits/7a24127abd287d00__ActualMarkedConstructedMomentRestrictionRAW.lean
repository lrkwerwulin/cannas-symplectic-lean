import CannasHarness.Chapter30MarkedActualConstructedMomentRestriction
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 790000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

private abbrev X := ℝ × ℝ
private abbrev Two := X [⋀^Fin 2]→L[ℝ] ℝ

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
private def area : Two := markedExteriorOne (fun p : X => seed p) 0
private def B (_ : X) : Two := area

private theorem area_slots (u v : X) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

namespace CompactMoving
private abbrev G := Equiv.Perm (Fin 2)
private abbrev Z := Fin 0 → ℝ
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
local instance : Unique Z := ⟨⟨fun _ => 0⟩,fun _ => funext fun i => Fin.elim0 i⟩
local instance : ChartedSpace Z G := ChartedSpace.of_discreteTopology

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sg_apply (g : G) (x : ℝ) : sg g x = (↑(↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sg_cont : Continuous (fun q : G × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr fun g => (sg g).continuous

local notation "R" => (splitLinearRepresentation sg sg)

private def A (_ : ℝ) : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
private def m (_ : X) : Z →L[ℝ] ℝ := 0
private def K : Set X := markedSplitOrbit sg sg 1
private def flip : G := Equiv.swap (0 : Fin 2) 1

private theorem hflip (p : X) : R flip p = -p := by
  change R flip p = (-p.1,-p.2)
  rw [splitLinearRepresentation_apply]
  simp [sg_apply,flip,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]

private theorem hplus : ((1:ℝ),0) ∈ K :=
  ⟨1,by
    change R 1 ((1:ℝ),0) = (1,0)
    exact congrArg (fun L : X ≃L[ℝ] X => L (1,0)) (map_one R)⟩

private theorem hminus : ((-1:ℝ),0) ∈ K :=
  ⟨flip,by
    change R flip ((1:ℝ),0) = (-1,0)
    simp [hflip]⟩

private theorem invariant (g : G) (p u v : X) :
    B (R g p) ![R g u,R g v] = B p ![u,v] := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg|hg <;>
    simp [B,area_slots,splitLinearRepresentation_apply,sg_apply,hg]

private theorem closed (p : X) : markedExteriorTwo B p = 0 := by
  ext w
  have hD : Module.finrank ℝ X = 2 := by norm_num [Module.finrank_prod,Module.finrank_self]
  have hW : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [hD] at hh
    norm_num at hh
  exact (markedExteriorTwo B p).toAlternatingMap.map_linearDependent w hW

private theorem nd (p : X) : markedTwoLeftNondegenerate (B p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [B,area_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private theorem m_hamiltonian : MarkedNativeHamiltonianOn R univ B m := by
  constructor
  · intro p _
    exact mdifferentiable_of_subsingleton 1
  · intro p _
    change DifferentiableAt ℝ (fun _ : X => (0 : Z →L[ℝ] ℝ)) p
    exact differentiableAt_const _
  · intro p _ ξ v
    have hξ : ξ = (0 : Z) := Subsingleton.elim (α := Z) ξ 0
    have hm : (fun q : X => m q (0 : Z)) = fun _ => (0:ℝ) :=
      funext fun q => (m q).map_zero
    have hz : markedNativeOrbitGenerator (D := Z) R p (0 : Z) = 0 :=
      (mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,X) (fun g : G => R g p) 1).map_zero
    rw [hξ,hm,hz,fderiv_const_apply,B,area_slots]
    simp

private theorem comparison :
    ∃ (a : OpenPartialHomeomorph X X) (Φ : OpenPartialHomeomorph X X)
      (d : OpenPartialHomeomorph X X),
      MarkedConstructedCompactOrbitComparison sg sg sg A univ univ univ 1 B B a Φ d := by
  have hA : ContDiffOn ℝ ∞ (fun y => (A y : X →L[ℝ] X)) univ := by
    change ContDiffOn ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.id ℝ X) univ
    exact contDiffOn_const
  exact exists_marked_compact_orbit_symplectic_comparison_of_closed_split_forms sg sg sg A isOpen_univ
    hA (fun _ _ _ => rfl) sg_cont sg_cont (fun _ _ _ _ _ => rfl) (fun _ => mem_univ _)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) B B
    contDiffOn_const contDiffOn_const (fun p _ => closed p) (fun q _ => closed q)
    (fun g p _ _ => invariant g p) (fun g q _ _ => invariant g q)
    (fun _ _ _ _ => by ext w; rfl) (fun y _ _ => nd (y,0))

-- An actual compact moving sign orbit is retained by the exact
-- restriction of the constructed comparison, not a supplied d.
example :
    ∃ d e : OpenPartialHomeomorph X X,
      e = markedMomentRadialRestriction d ∧ e.source = markedRadialCore d.source ∧
      e.target = d '' markedRadialCore d.source ∧
      ((1:ℝ),0) ∈ e.source ∧ ((-1:ℝ),0) ∈ e.source ∧ K ⊆ e.target ∧
      (∀ p ∈ e.source, ∀ t ∈ Icc (0:ℝ) 1, markedRadial (p,t) ∈ e.source) ∧
      EqOn (m ∘ e) m e.source ∧ EqOn (m ∘ e.symm) m e.target ∧
      e ((-1:ℝ),0) = -e ((1:ℝ),0) := by
  obtain ⟨_,_,d,H⟩ := comparison
  let e := markedMomentRadialRestriction d
  have T := actual_constructed_compact_orbit_moment_radial_restriction sg sg sg H
    m m m_hamiltonian m_hamiltonian (fun _ _ _ => rfl)
  have hm := (T.phase flip).2.2.1 ((1:ℝ),0) (T.sourceOrbit hplus)
  exact ⟨d,e,T.sameRestrictedMap,T.source_eq,T.target_eq,T.sourceOrbit hplus,
    T.sourceOrbit hminus,T.targetOrbit,T.radialInSource,T.forwardMoment,T.inverseMoment,
    by simpa [hflip] using hm⟩

end CompactMoving

namespace NonzeroNativeGenerator
private abbrev G := Multiplicative ℝ
local instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace ℝ)
local instance : ChartedSpace ℝ G := inferInstanceAs (ChartedSpace ℝ ℝ)

private def expUnits (s : ℝ) : G →* ℝˣ where
  toFun g := Units.mk0 (Real.exp (s*Multiplicative.toAdd g)) (Real.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    change Real.exp (s*0) = 1
    simp
  map_mul' g h := by
    apply Units.ext
    change Real.exp (s*(Multiplicative.toAdd g+Multiplicative.toAdd h)) =
      Real.exp (s*Multiplicative.toAdd g)*Real.exp (s*Multiplicative.toAdd h)
    rw [mul_add,Real.exp_add]

private def L (s : ℝ) : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp (expUnits s)

private theorem L_apply (s : ℝ) (t : G) (x : ℝ) :
    L s t x = Real.exp (s*Multiplicative.toAdd t)*x := rfl

local notation "R" => (splitLinearRepresentation (L 1) (L (-1)))

private theorem orbit_hasDerivAt (p : X) :
    HasDerivAt (fun t : ℝ => R (Multiplicative.ofAdd t) p) (p.1,-p.2) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => Real.exp t*p.1) p.1 0 := by
    simpa using (Real.hasDerivAt_exp (0:ℝ)).mul_const p.1
  have hn := (hasDerivAt_id (0:ℝ)).neg
  have h₂ : HasDerivAt (fun t : ℝ => Real.exp (-t)*p.2) (-p.2) 0 := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_exp (-(0:ℝ))).comp (0:ℝ) hn).mul_const p.2
  have hF : (fun t : ℝ => R (Multiplicative.ofAdd t) p) =
      fun t : ℝ => (Real.exp t*p.1,Real.exp (-t)*p.2) := by
    funext t
    simp [splitLinearRepresentation_apply,L_apply]
  rw [hF]
  exact HasFDerivAtFilter.prodMk h₁ h₂

private theorem orbit_diff (p : X) :
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X) (fun g : G => R g p) 1 :=
  (orbit_hasDerivAt p).differentiableAt.mdifferentiableAt

private theorem generator (p : X) (ξ : ℝ) :
    markedNativeOrbitGenerator (D := ℝ) R p ξ = (ξ*p.1,-(ξ*p.2)) := by
  unfold markedNativeOrbitGenerator
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,X) (fun t : ℝ => R (Multiplicative.ofAdd t) p) 0 ξ = _
  rw [mfderiv_eq_fderiv,(orbit_hasDerivAt p).hasFDerivAt.fderiv]
  change ξ • (p.1,-p.2) = (ξ*p.1,-(ξ*p.2))
  simp [smul_eq_mul,mul_neg]

private def b (p : X) : ℝ := p.1*p.2
private def Db (p : X) : X →L[ℝ] ℝ :=
  p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem Db_correct (p : X) : HasFDerivAt b (Db p) p := by
  have hf : ((ContinuousLinearMap.fst ℝ ℝ ℝ : X → ℝ) *
      (ContinuousLinearMap.snd ℝ ℝ ℝ : X → ℝ)) = b := rfl
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  rw [hf] at h
  simpa [Db,add_comm] using h

private theorem b_cont : Continuous b := continuous_fst.mul continuous_snd
private def O : Set X := b ⁻¹' Ioo (-1) 1 ∪ b ⁻¹' Ioo 2 3
private theorem O_open : IsOpen O :=
  (isOpen_Ioo.preimage b_cont).union (isOpen_Ioo.preimage b_cont)

private def shift (p : X) : ℝ := if 2 < b p then 1 else 0
private def μ₀ (p : X) : ℝ →L[ℝ] ℝ := b p • ContinuousLinearMap.id ℝ ℝ
private def μ₁ (p : X) : ℝ →L[ℝ] ℝ := (b p+shift p) • ContinuousLinearMap.id ℝ ℝ

private theorem shift_near {p : X} (hp : p ∈ O) : shift =ᶠ[𝓝 p] (fun _ => shift p) := by
  rcases hp with h|h
  · filter_upwards [(isOpen_Ioo.preimage b_cont).mem_nhds h] with q hq
    change b q ∈ Ioo (-1:ℝ) 1 at hq
    change b p ∈ Ioo (-1:ℝ) 1 at h
    have hq' : ¬ 2 < b q := by linarith [hq.2]
    have hp' : ¬ 2 < b p := by linarith [h.2]
    simp [shift,hq',hp']
  · filter_upwards [(isOpen_Ioo.preimage b_cont).mem_nhds h] with q hq
    change b q ∈ Ioo (2:ℝ) 3 at hq
    change b p ∈ Ioo (2:ℝ) 3 at h
    simp [shift,hq.1,h.1]

private theorem b_component_deriv (p : X) (ξ c : ℝ) :
    HasFDerivAt (fun q => (b q+c)*ξ) (ξ • Db p) p :=
  ((Db_correct p).add_const c).mul_const ξ

private theorem contraction (p : X) (ξ : ℝ) (v : X) :
    (ξ • Db p) v = B p ![markedNativeOrbitGenerator R p ξ,v] := by
  rw [B,area_slots,generator]
  simp [Db,smul_eq_mul]
  ring

private theorem H₀ : MarkedNativeHamiltonianOn R O B μ₀ := by
  constructor
  · exact fun p _ => orbit_diff p
  · intro p _
    exact (Db_correct p).differentiableAt.smul (differentiableAt_const _)
  · intro p _ ξ v
    let c : ℝ := ξ
    have he : (fun q : X => μ₀ q ξ) = fun q => (b q+0)*c := by
      funext q
      simp [μ₀,c,smul_eq_mul]
    rw [he,(b_component_deriv p c 0).fderiv]
    exact contraction p c v

private theorem H₁ : MarkedNativeHamiltonianOn R O B μ₁ := by
  constructor
  · exact fun p _ => orbit_diff p
  · intro p hp
    have hc : DifferentiableAt ℝ (fun q => (b q+shift p) • ContinuousLinearMap.id ℝ ℝ) p :=
      ((Db_correct p).add_const (shift p)).differentiableAt.smul (differentiableAt_const _)
    apply hc.congr_of_eventuallyEq
    filter_upwards [shift_near hp] with q hq
    simp [μ₁,hq]
  · intro p hp ξ v
    let c : ℝ := ξ
    have hd := b_component_deriv p c (shift p)
    have he : (fun q : X => μ₁ q ξ) =ᶠ[𝓝 p] fun q => (b q+shift p)*c := by
      filter_upwards [shift_near hp] with q hq
      simp [μ₁,hq,c,smul_eq_mul]
    rw [(hd.congr_of_eventuallyEq he).fderiv]
    exact contraction p c v

private def d : OpenPartialHomeomorph X X := (OpenPartialHomeomorph.refl X).restrOpen O O_open
private theorem d_source : d.source = O := by
  change univ ∩ O = O
  exact univ_inter _
private theorem d_fun : (d : X → X) = id := rfl
private theorem d_target : d.target = O := by
  have hd := d.image_source_eq_target
  rw [d_fun,d_source,image_id] at hd
  exact hd.symm

private theorem retained_moments : EqOn (μ₁ ∘ d) μ₀ (markedRadialCore d.source) := by
  have hD : ContDiffOn ℝ ∞ d d.source := by rw [d_fun]; exact contDiff_id.contDiffOn
  have hF : EqOn (markedTwoPullback d B) B d.source := by
    intro p _
    rw [d_fun,markedTwoPullback,fderiv_id]
    ext w
    rfl
  exact marked_native_moment_equality_on_retained_radial_core (L 1) (L (-1)) (L (-1)) d hD
    (fun _ _ _ => rfl) hF (d_source.symm ▸ H₀) (d_target.symm ▸ H₁)
    (fun _ _ => rfl) (fun y _ => by
      have hs : shift (y,0) = 0 := by norm_num [shift,b]
      simp [μ₁,μ₀,hs])

-- The canonical native generator and positive-sign Hamiltonian
-- equations are nonzero, and the moments coincide at an actual
-- off-mark point of the retained radial core.
example :
    let p : X := (1,1/2)
    p ∈ markedRadialCore d.source ∧
      markedNativeOrbitGenerator (D := ℝ) R p (1:ℝ) = (1,-(1/2)) ∧
      μ₁ (d p) = μ₀ p ∧ μ₀ p 1 = 1/2 := by
  let p : X := (1,1/2)
  have h : p ∈ markedRadialCore d.source := by
    intro t ht
    change markedRadial (p,t) ∈ d.source
    rw [d_source]
    left
    change (1:ℝ) * (t • (1/2:ℝ)) ∈ Ioo (-1) 1
    rw [one_mul,smul_eq_mul]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨h,by norm_num [p,generator],retained_moments h,by norm_num [p,μ₀,b,smul_eq_mul]⟩

-- The disconnected farther open really is present in d.source.
-- The normal segment exits d.source, and original moment equality
-- fails there despite the verified positive equations and anchors.
example :
    let p : X := (1,5/2)
    p ∈ d.source ∧ p ∉ markedRadialCore d.source ∧ μ₁ (d p) ≠ μ₀ p := by
  let p : X := (1,5/2)
  refine ⟨?_,?_,?_⟩
  · rw [d_source]
    right
    norm_num [p,b]
  · intro hp
    have hh := hp (3/5) (by norm_num : (3/5:ℝ) ∈ Icc 0 1)
    change markedRadial (p,(3/5:ℝ)) ∈ d.source at hh
    rw [d_source] at hh
    norm_num [O,markedRadial,p,b,smul_eq_mul] at hh
  · intro h
    have hh := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h
    rw [d_fun] at hh
    norm_num [p,μ₁,μ₀,shift,b,smul_eq_mul] at hh

#print axioms generator
#print axioms H₀
#print axioms H₁
#print axioms retained_moments
end NonzeroNativeGenerator

#print axioms MarkedNativeHamiltonianOn.mono
#print axioms marked_native_moment_equality_on_retained_radial_core
#print axioms marked_moment_radial_restriction_domains
#print axioms actual_constructed_compact_orbit_moment_radial_restriction
end Cannas.ActualCoisotropicAffine
