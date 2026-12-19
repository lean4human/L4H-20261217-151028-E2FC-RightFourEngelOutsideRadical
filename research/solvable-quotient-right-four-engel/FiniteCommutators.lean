-- Finite commutator criteria from wanghuan-520, shared under CC BY 4.0.
-- https://github.com/lean4human/L4H-20261217-151028-E2FC-RightFourEngelOutsideRadical/pull/3#issuecomment-7846488848
import Mathlib

namespace RightFourEngel
open Subgroup
open scoped commutatorElement

def commWords {G : Type*} [Group G] (t : Set G) : ℕ → Set G
  | 0 => t
  | n+1 => (fun p : G × G => ⁅p.1, p.2⁆) '' (commWords t n ×ˢ t)

theorem commWords_finite {G : Type*} [Group G] {t : Set G} (ht : t.Finite) (n : ℕ) :
    (commWords t n).Finite := by
  induction n with
  | zero => exact ht
  | succ n ih => exact (ih.prod ht).image _

theorem map_commWords {G H : Type*} [Group G] [Group H] (f : G →* H)
    (t : Set G) (n : ℕ) : f '' commWords t n = commWords (f '' t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [commWords]
    rw [← ih]
    ext x
    constructor
    · rintro ⟨_, ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩, rfl⟩
      exact ⟨(f a, f b), ⟨⟨a,ha,rfl⟩, ⟨b,hb,rfl⟩⟩, (map_commutatorElement f a b).symm⟩
    · rintro ⟨⟨_,_⟩, ⟨⟨a,ha,rfl⟩, ⟨b,hb,rfl⟩⟩, rfl⟩
      exact ⟨⁅a,b⁆, ⟨(a,b), ⟨ha,hb⟩,rfl⟩, map_commutatorElement f a b⟩

universe u
theorem nilpotent_of_commWords_eq_one (n : ℕ) :
    ∀ {G : Type u} [Group G] (t : Set G), closure t = ⊤ →
      (∀ x ∈ commWords t n, x = 1) → Group.IsNilpotent G := by
  induction n with
  | zero =>
    intro G _ t ht h
    have hsub : closure t ≤ ⊥ := (closure_le _).mpr fun x hx => mem_bot.mpr (h x hx)
    exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨0, by simpa [ht] using le_antisymm (ht ▸ hsub) bot_le⟩
  | succ n ih =>
    intro G _ t ht h
    let f := QuotientGroup.mk' (center G)
    have hc : ∀ x ∈ commWords t n, x ∈ center G := by
      intro x hx
      rw [← centralizer_univ, ← coe_top, ← ht, centralizer_closure]
      apply mem_centralizer_iff.mpr
      intro y hy
      exact (commutatorElement_eq_one_iff_commute.mp (h _ ⟨(x,y),⟨hx,hy⟩,rfl⟩)).symm
    have hgen : closure (f '' t) = ⊤ := by
      rw [← MonoidHom.map_closure, ht, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    apply Group.of_quotient_center_nilpotent
    apply ih (f '' t) hgen
    rw [← map_commWords]
    rintro _ ⟨x,hx,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (hc x hx)

theorem commWords_subset_lowerCentralSeries {G : Type*} [Group G] (t : Set G)
    (n : ℕ) : commWords t n ⊆ (closure t).lowerCentralSeries n := by
  induction n with
  | zero => exact subset_closure
  | succ n ih =>
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact Subgroup.commutator_mem_commutator (ih ha) (subset_closure hb)

theorem finite_subset_directed_sSup {G : Type*} [Group G] (C : Set (Subgroup G))
    (hne : C.Nonempty) (hdir : DirectedOn (· ≤ ·) C) (S : Set G) (hs : S.Finite)
    (hle : S ⊆ (sSup C : Subgroup G)) : ∃ N ∈ C, S ⊆ N := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨N, hn⟩ := hne
    exact ⟨N, hn, Set.empty_subset _⟩
  | insert ha hs ih =>
    obtain ⟨N, hn, hN⟩ := ih (fun x hx => hle (Set.mem_insert_of_mem _ hx))
    obtain ⟨M, hm, hM⟩ := (mem_sSup_of_directedOn hne hdir).mp (hle (Set.mem_insert _ _))
    obtain ⟨P, hp, hnp, hmp⟩ := hdir N hn M hm
    exact ⟨P, hp, fun x hx => by
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hmp hM
      · exact hnp (hN hx)⟩

theorem nilpotent_image_iff_commWords {G H : Type u} [Group G] [Group H]
    (f : G →* H) (t : Set G) :
    Group.IsNilpotent (closure (f '' t)) ↔
      ∃ n, commWords t n ⊆ f.ker := by
  constructor
  · intro hn
    obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries (closure (f '' t))).mp hn
    refine ⟨n, fun x hx => ?_⟩
    have hx' : f x ∈ commWords (f '' t) n := by
      rw [← map_commWords]
      exact ⟨x,hx,rfl⟩
    have h := commWords_subset_lowerCentralSeries (f '' t) n hx'
    rw [hn] at h
    exact mem_bot.mp h
  · rintro ⟨n, hn⟩
    let J := closure (f '' t)
    let U := J.subtype ⁻¹' (f '' t)
    have image : J.subtype '' U = f '' t := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, subset_closure hx⟩,hx,rfl⟩
    have hgen : closure U = ⊤ := by
      apply (Subgroup.map_injective J.subtype_injective)
      rw [MonoidHom.map_closure, image, Subgroup.map_top, Subgroup.range_subtype]
    apply nilpotent_of_commWords_eq_one n U hgen
    intro x hx
    have hx' : (x : H) ∈ commWords (f '' t) n := by
      rw [← image, ← map_commWords]
      exact ⟨x,hx,rfl⟩
    rw [← map_commWords] at hx'
    obtain ⟨y,hy,he⟩ := hx'
    apply Subtype.ext
    exact he.symm.trans (hn hy)

end RightFourEngel
