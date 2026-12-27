module

public import MusicConjectures.Paths.BackbiteOneThreeCheck

/-!
# Steps 1 and 3: the certificates

Printed by `scripts/backbite_slide_cert.py` from the trees of cases that
`scripts/backbite_slide.cpp` finds. Nothing here is trusted: `BackbiteOneThree` has the kernel check them.
-/

@[expose] public section

namespace Backbite.OneThree

/-- On the integers, for 17 notes or more. -/
def cert : List Op := [
  .loc (-1), .pre (-1), .loc (-3), .pre (-3), .suc 1, .suc (-1), .win [], .suc (-3), .loc 3, .pre 3,
  .suc (-1), .win [], .suc 2, .win [some (-1), none, some 3, none, some (-1)],
  .win [some (-1), some 1, some 5], .suc (-1), .win [], .win [some (-1), some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some (-1), some 1, some 3], .win [some (-1), some (-3)],
  .suc 1, .suc (-3), .loc 3, .suc 3, .pre 3, .suc (-1), .win [], .suc (-4),
  .win [some (-1), none, some (-3)], .win [some (-1), some (-5), some (-3), some (-5)],
  .win [some (-3), some (-7)], .suc 4, .suc 2, .win [some (-1), some 1, some 3, some 7], .pre 3,
  .suc (-1), .win [], .suc (-4), .win [some (-1), none, some (-3)],
  .win [some (-1), some (-5), some (-3), some (-5)], .win [some (-3), some (-7)], .loc 5, .pre 5,
  .suc (-1), .win [], .suc (-4), .win [some (-1), none, some (-3)],
  .win [some (-1), some (-5), some (-3), some (-5)], .win [some (-3), some (-7)], .suc 2, .suc 2,
  .suc 2, .pre 3, .loc 5, .pre 5, .suc 5, .suc 3, .win [none, some 2], .loc 7, .pre 4, .pre 7,
  .suc 3, .win [some 3, some 5, some 7, some 5], .win [some 3, some 5, some 7], .pre 4, .suc 2,
  .suc 2, .suc 2, .suc 2, .loc 5, .suc 5, .suc 3, .win [some (-1), some 1, some 3, some 5],
  .win [some (-1), some 1, some 3, some 5], .suc 2, .suc 2, .suc (-1), .win [], .suc (-3), .loc 3,
  .pre 3, .loc (-5), .suc (-5), .loc 5, .pre 5, .loc 2, .suc 2, .suc 2, .suc 2,
  .win [some (-1), none, some 3], .win [some (-1), some 1, some 5],
  .win [some (-1), some 1, some 5], .pre 5, .suc 3, .suc 2, .win [some (-1), some 1, some 5],
  .win [some (-1), some 1, some 5], .win [some (-1), some (-5), some (-3), some (-5)],
  .win [some (-3), some (-5)], .pre (-5), .win [some (-1), some (-5), some (-3), some (-5)],
  .win [some (-3), some (-5)], .win [some (-1), some 1, some 3, some 1],
  .win [some (-1), some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some (-1), some 1, some 3], .loc (-5), .pre (-2), .pre (-5), .suc (-5), .loc 3, .pre 3,
  .suc (-1), .win [], .suc 2, .win [some (-1), none, some 3, none, some (-1)],
  .win [some (-1), some 1, some 5], .suc (-1), .win [], .win [some (-1), some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some (-1), some 1, some 3], .pre (-2),
  .win [some (-1), some (-3), some (-5)], .pre (-2), .pre (-3), .suc (-1), .loc (-5), .pre (-5),
  .suc (-3), .win [some (-1)], .win [some (-1), some (-3), some (-5)], .win [some (-1), some (-3)],
  .pre (-2), .win [some (-3), some (-1), some 1, some (-3)], .win [some (-3), some (-5), some (-3)],
  .win [some (-1), some (-3)], .win [some (-1)], .win [some (-1)], .loc (-1), .pre (-1), .loc 1,
  .pre 1, .suc 3, .loc (-3), .pre (-3), .suc (-1), .win [], .suc 1, .suc (-3), .suc (-1), .win [],
  .suc (-4), .win [some 1, some (-1), none, some (-3), none, some (-1)],
  .win [some (-1), some (-5), some (-3), some (-5)], .win [some (-3), some (-7)], .suc (-1),
  .win [], .pre (-3), .pre (-2), .win [some (-1)], .win [some (-3), some (-5), some (-3)],
  .win [some (-1), some (-3)], .win [], .win [some 1, some 3], .win [some 1], .pre 1,
  .win [some (-1), some 1, some 3, some 1], .win [some 1], .win [some (-1)], .win [some (-1)]]

/-- On 9 notes. -/
def cert9 : List Op := [
  .loc 8, .pre 8, .loc 6, .pre 6, .suc 1, .suc 8, .win [], .suc 6, .loc 2, .suc 8, .win [], .loc 3,
  .suc 3, .suc 8, .suc 3, .win [some 8, some 1], .pre 7, .pre 3, .suc 8, .win [],
  .win [some 8, some 4, some 2, some 7], .win [some 3, some 5, some 0], .suc 1, .suc 6, .loc 4,
  .pre 4, .suc 4, .win [some 8, some 4, some 6], .suc 8, .win [],
  .win [some 8, some 1, some 3, some 1], .pre 6, .loc 3, .suc 6, .win [some 8], .suc 6,
  .win [some 8], .pre 3, .suc 8, .loc 2, .suc 2, .suc 2,
  .win [some 8, some 6, none, some 5, none, some 6], .win [some 8, some 6, some 8, some 3], .suc 6,
  .suc 6, .win [some 8, some 6], .win [some 8], .win [some 8], .loc 1, .pre 1, .loc 8, .pre 8,
  .win [some 8, some 1, some 3, some 1], .win [some 1, some 5, some 0], .pre 8, .suc 3, .suc 1,
  .loc 4, .suc 8, .suc 4, .pre 4, .loc 6, .suc 8, .win [], .win [some 8, some 1, some 5], .win [],
  .win [some 1, some 3], .win [some 8], .win [some 1], .win [some 1]]

/-- On 10 notes. -/
def cert10 : List Op := [
  .loc 9, .pre 9, .loc 7, .pre 7, .suc 1, .suc 9, .win [], .suc 7, .loc 3, .pre 3, .suc 3, .loc 5,
  .pre 5, .suc 5, .win [some 9, some 1], .suc 9, .win [], .suc 9, .win [], .pre 3, .suc 3,
  .win [some 9, some 1], .suc 1, .loc 3, .pre 3, .win [some 9, some 1, some 3, some 1],
  .win [some 9, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 9, some 1, some 3], .suc 7, .loc 3, .pre 3, .suc 3, .loc 5, .pre 5, .suc 5,
  .win [some 9, some 5, some 7], .suc 9, .win [], .suc 9, .win [], .pre 3, .suc 3, .win [some 7],
  .suc 9, .win [], .pre 7, .suc 9, .loc 5, .pre 5, .suc 7, .win [some 9],
  .win [some 9, some 7, some 5], .win [some 9, some 7], .suc 1,
  .win [some 7, some 9, some 1, some 7], .suc 7, .win [some 9], .win [some 9, some 7],
  .win [some 9], .win [some 9], .loc 1, .pre 1, .loc 9, .pre 9,
  .win [some 9, some 1, some 3, some 1], .win [some 9], .pre 9, .suc 3, .loc 7, .pre 7, .suc 9,
  .win [], .suc 1, .suc 7, .loc 5, .pre 5, .suc 5,
  .win [some 1, some 5, none, some 4, none, some 5], .suc 9, .win [], .pre 7, .suc 1, .win [some 9],
  .suc 7, .win [some 1, none, some 8, some 0], .win [some 9, some 7], .win [], .suc 9, .win [],
  .win [some 1, some 9, some 3, some 9], .win [some 1], .win [some 1]]

/-- On 11 notes. -/
def cert11 : List Op := [
  .loc 10, .pre 10, .loc 8, .pre 8, .suc 1, .suc 10, .win [], .suc 8, .loc 3, .pre 3, .loc 6,
  .pre 7, .loc 2, .suc 10, .win [], .loc 5, .suc 3, .suc 10, .suc 5, .win [some 10, some 1], .pre 7,
  .suc 10, .win [], .pre 7, .pre 3, .win [some 3, some 1, some 3], .win [some 10, some 1, some 3],
  .win [some 10, some 8], .suc 10, .win [], .win [some 8, some 2, some 0], .suc 7,
  .win [some 10, none, some 8], .win [some 10, some 6, some 8, some 6], .win [some 8, some 4],
  .pre 8, .suc 10, .loc 6, .pre 6, .suc 8, .win [some 10], .win [some 10, some 8, some 6],
  .win [some 10, some 8], .suc 1, .win [some 8, some 10, some 1, some 8],
  .win [some 10, some 8, some 4, some 2], .win [some 10, some 8], .win [some 10], .win [some 10],
  .loc 1, .pre 1, .loc 10, .pre 10, .win [some 10, some 1, some 3, some 1], .win [some 10], .pre 10,
  .suc 3, .loc 8, .pre 8, .suc 10, .win [], .suc 1, .suc 10, .win [],
  .win [some 10, some 1, some 7, some 9], .pre 8, .suc 1, .win [some 10],
  .win [some 10, some 8, some 4, some 0], .win [some 10, some 8], .win [], .win [some 1, some 3],
  .win [some 10], .win [some 1], .win [some 1]]

/-- On 12 notes. -/
def cert12 : List Op := [
  .loc 11, .pre 11, .loc 9, .pre 9, .suc 1, .suc 11, .win [], .suc 9, .loc 3, .pre 3, .suc 11,
  .win [], .suc 2, .win [some 11, none, some 3, none, some 11], .win [some 11, some 1, some 5],
  .suc 11, .win [], .win [some 11, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 11, some 1, some 3], .win [some 11, some 9], .suc 1, .suc 9, .loc 3, .pre 3, .suc 11,
  .win [], .suc 8, .win [some 11, none, some 9], .win [some 11, some 7, some 9, some 7],
  .win [some 9, some 5], .loc 5, .pre 5, .suc 5, .loc 7, .suc 3, .pre 7, .suc 7,
  .win [some 11, some 7, some 9], .suc 11, .win [], .suc 2, .suc 2, .suc 2, .pre 3, .suc 3, .suc 2,
  .win [some 9, some 3, some 5], .suc 11, .win [], .suc 9, .loc 3, .pre 3, .loc 7, .suc 11, .win [],
  .suc 3, .pre 7, .pre 7, .suc 7, .win [some 11, some 1, none, some 6],
  .win [some 11, some 1, some 3, some 1], .pre 3, .suc 3, .win [some 11, some 1], .loc 7, .pre 10,
  .pre 7, .suc 7, .loc 3, .pre 3, .suc 3, .loc 5, .pre 5, .suc 5,
  .win [some 11, some 9, some 5, some 3], .suc 11, .win [], .suc 11, .win [], .pre 3, .suc 3,
  .win [some 11, some 9, none, some 4], .pre 10, .pre 9, .suc 11, .loc 7, .pre 7, .suc 9,
  .win [some 11], .win [some 11, some 9, some 7], .win [some 11, some 9], .pre 10,
  .win [some 9, some 11, some 1, some 9], .win [some 9, some 7, some 9], .win [some 11, some 9],
  .win [some 11], .win [some 11], .loc 1, .pre 1, .loc 11, .pre 11,
  .win [some 11, some 1, some 3, some 1], .win [some 11], .pre 11, .suc 3, .loc 9, .pre 9, .suc 11,
  .win [], .suc 1, .suc 9, .suc 11, .win [], .suc 8,
  .win [some 1, some 11, none, some 9, none, some 11], .suc 7, .win [some 1, none, some 6], .suc 5,
  .win [some 1, some 5, some 9, some 1], .suc 11, .win [], .pre 9, .pre 10, .win [some 11],
  .win [some 9, some 7, some 9], .win [some 11, some 9], .win [], .win [some 1, some 3],
  .win [some 11], .win [some 1], .win [some 1]]

/-- On 13 notes. -/
def cert13 : List Op := [
  .loc 12, .pre 12, .loc 10, .pre 10, .suc 1, .suc 12, .win [], .suc 10, .loc 3, .pre 3, .suc 12,
  .win [], .suc 2, .win [some 12, none, some 3, none, some 12], .win [some 12, some 1, some 5],
  .suc 12, .win [], .win [some 12, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 12, some 1, some 3], .win [some 12, some 10], .suc 1, .suc 10, .loc 3, .pre 3, .suc 12,
  .win [], .suc 9, .win [some 12, none, some 10], .win [some 12, some 8, some 10, some 8],
  .win [some 10, some 6], .loc 5, .pre 5, .suc 5, .loc 6, .pre 6, .suc 6, .loc 8, .pre 8, .suc 8,
  .win [some 12, some 8, some 10], .suc 12, .win [], .suc 3, .suc 3, .pre 4, .pre 4, .suc 2, .suc 2,
  .suc 2, .suc 2, .win [some 10, some 6], .pre 3, .loc 5, .pre 4, .suc 2, .suc 2,
  .win [some 12, some 1, some 3, some 7], .suc 12, .win [], .suc 10, .loc 3, .pre 3, .suc 12,
  .win [], .win [some 10, some 4, some 2, some 0], .suc 9, .win [some 12, none, some 10],
  .win [some 12, some 8, some 10, some 8], .win [some 10, some 6],
  .win [some 12, some 1, some 3, some 1], .win [some 12, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 12, some 1, some 3], .loc 8, .pre 11, .pre 8, .suc 8,
  .loc 3, .pre 3, .suc 12, .win [], .win [some 10, some 4, some 2, some 0], .suc 12, .win [],
  .pre 7, .pre 3, .win [some 3, some 1, some 3], .win [some 12, some 1, some 3], .pre 11,
  .win [some 12, some 10, some 8], .pre 11, .pre 10, .suc 12, .loc 8, .pre 8, .suc 10,
  .win [some 12], .win [some 12, some 10, some 8], .win [some 12, some 10], .pre 11,
  .win [some 10, some 12, some 1, some 10], .win [some 10, some 8, some 10],
  .win [some 12, some 10], .win [some 12], .win [some 12], .loc 1, .pre 1, .loc 12, .pre 12,
  .win [some 12, some 1, some 3, some 1], .win [some 12], .pre 12, .suc 3, .loc 10, .pre 10,
  .suc 12, .win [], .suc 1, .suc 10, .suc 12, .win [], .suc 9,
  .win [some 1, some 12, none, some 10, none, some 12], .win [some 12, some 8, some 10, some 8],
  .win [some 10, some 6], .suc 12, .win [], .pre 10, .pre 11, .win [some 12],
  .win [some 10, some 8, some 10], .win [some 12, some 10], .win [], .win [some 1, some 3],
  .win [some 12], .win [some 1], .win [some 1]]

/-- On 14 notes. -/
def cert14 : List Op := [
  .loc 13, .pre 13, .loc 11, .pre 11, .suc 1, .suc 13, .win [], .suc 11, .loc 3, .pre 3, .suc 13,
  .win [], .suc 2, .win [some 13, none, some 3, none, some 13], .win [some 13, some 1, some 5],
  .suc 13, .win [], .win [some 13, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 13, some 1, some 3], .win [some 13, some 11], .suc 1, .suc 11, .loc 3, .suc 3, .pre 3,
  .suc 13, .win [], .suc 10, .win [some 13, none, some 11], .win [some 13, some 9, some 11, some 9],
  .win [some 11, some 7], .suc 4, .suc 2, .win [some 13, some 1, some 3, some 7], .pre 3, .suc 13,
  .win [], .suc 10, .win [some 13, none, some 11], .suc 9,
  .win [some 13, some 1, none, some 8, some 10], .win [some 11, some 7], .loc 5, .pre 5, .suc 5,
  .suc 13, .win [], .suc 10, .win [some 13, none, some 11], .suc 9,
  .win [some 13, some 1, none, some 8, some 10], .suc 7,
  .win [some 13, some 1, none, some 8, some 10], .suc 2, .suc 2, .loc 5, .pre 5, .pre 3, .suc 5,
  .loc 7, .pre 7, .suc 3, .win [some 3, some 5, some 7, some 5], .win [some 3, some 5, some 7],
  .pre 4, .suc 3, .win [none, some 2], .suc 5, .win [some 13, some 1, some 3, some 5], .suc 3,
  .win [some 13, some 1, some 3, some 5], .suc 2, .suc 2, .suc 2, .suc 2, .suc 13, .win [], .suc 11,
  .loc 3, .pre 3, .loc 5, .pre 5, .loc 2, .suc 2, .suc 2, .suc 2, .win [some 13, none, some 3],
  .win [some 13, some 1, some 5], .pre 5, .suc 3, .suc 2, .win [some 13, some 1, some 5],
  .win [some 13, some 1, some 3, some 1], .win [some 13, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 13, some 1, some 3], .loc 9, .pre 12, .pre 9, .suc 9,
  .loc 3, .pre 3, .suc 13, .win [], .suc 2, .win [some 13, none, some 3, none, some 13],
  .win [some 13, some 1, some 5], .suc 13, .win [], .win [some 13, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 13, some 1, some 3], .pre 12,
  .win [some 13, some 11, some 9], .pre 12, .pre 11, .suc 13, .loc 9, .pre 9, .suc 11,
  .win [some 13], .win [some 13, some 11, some 9], .win [some 13, some 11], .pre 12,
  .win [some 11, some 13, some 1, some 11], .win [some 11, some 9, some 11],
  .win [some 13, some 11], .win [some 13], .win [some 13], .loc 1, .pre 1, .loc 13, .pre 13,
  .win [some 13, some 1, some 3, some 1], .win [some 13], .pre 13, .suc 3, .loc 11, .pre 11,
  .suc 13, .win [], .suc 1, .suc 11, .suc 13, .win [], .suc 10,
  .win [some 1, some 13, none, some 11, none, some 13], .win [some 13, some 9, some 11, some 9],
  .win [some 13, some 1, some 7, some 11], .suc 13, .win [], .pre 11, .pre 12, .win [some 13],
  .win [some 11, some 9, some 11], .win [some 13, some 11], .win [], .win [some 1, some 3],
  .win [some 13], .win [some 1], .win [some 1]]

/-- On 15 notes. -/
def cert15 : List Op := [
  .loc 14, .pre 14, .loc 12, .pre 12, .suc 1, .suc 14, .win [], .suc 12, .loc 3, .pre 3, .suc 14,
  .win [], .suc 2, .win [some 14, none, some 3, none, some 14], .win [some 14, some 1, some 5],
  .suc 14, .win [], .win [some 14, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 14, some 1, some 3], .win [some 14, some 12], .suc 1, .suc 12, .loc 3, .suc 3, .pre 3,
  .suc 14, .win [], .suc 11, .win [some 14, none, some 12],
  .win [some 14, some 10, some 12, some 10], .win [some 12, some 8], .suc 2,
  .win [some 12, some 6, some 2], .pre 3, .suc 14, .win [], .suc 11, .win [some 14, none, some 12],
  .win [some 14, some 10, some 12, some 10], .win [some 12, some 8], .loc 5, .pre 5, .suc 14,
  .win [], .suc 11, .win [some 14, none, some 12], .win [some 14, some 10, some 12, some 10],
  .win [some 12, some 8], .suc 2, .suc 2, .suc 2, .pre 3, .loc 5, .pre 5, .suc 5, .suc 3,
  .win [none, some 2], .suc 8, .loc 6, .suc 3, .win [some 3, some 5, none, some 4], .loc 7, .suc 6,
  .win [some 14, none, some 5], .pre 4, .pre 4, .pre 4, .suc 14, .suc 2, .suc 2, .suc 2, .suc 2,
  .suc 14, .win [some 3, some 9, some 11], .suc 14, .win [], .suc 12, .loc 3, .pre 3, .loc 10,
  .suc 10, .loc 5, .pre 5, .loc 2, .suc 2, .suc 2, .suc 2, .win [some 14, none, some 3],
  .win [some 14, some 1, some 5], .win [some 14, some 1, some 5], .pre 5, .suc 3, .suc 2,
  .win [some 14, some 1, some 5], .win [some 14, some 1, some 5],
  .win [some 14, some 10, some 12, some 10], .win [some 12, some 10], .pre 10,
  .win [some 14, some 10, some 12, some 10], .win [some 12, some 10],
  .win [some 14, some 1, some 3, some 1], .win [some 14, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 14, some 1, some 3], .loc 10, .pre 13, .pre 10, .suc 10,
  .loc 3, .pre 3, .suc 14, .win [], .suc 2, .win [some 14, none, some 3, none, some 14],
  .win [some 14, some 1, some 5], .suc 14, .win [], .win [some 14, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 14, some 1, some 3], .pre 13,
  .win [some 14, some 12, some 10], .pre 13, .pre 12, .suc 14, .loc 10, .pre 10, .suc 12,
  .win [some 14], .win [some 14, some 12, some 10], .win [some 14, some 12], .pre 13,
  .win [some 12, some 14, some 1, some 12], .win [some 12, some 10, some 12],
  .win [some 14, some 12], .win [some 14], .win [some 14], .loc 1, .pre 1, .loc 14, .pre 14,
  .win [some 14, some 1, some 3, some 1], .win [some 14], .pre 14, .suc 3, .loc 12, .pre 12,
  .suc 14, .win [], .suc 1, .suc 12, .suc 14, .win [], .suc 11,
  .win [some 1, some 14, none, some 12, none, some 14], .win [some 14, some 10, some 12, some 10],
  .win [some 12, some 8], .suc 14, .win [], .pre 12, .pre 13, .win [some 14],
  .win [some 12, some 10, some 12], .win [some 14, some 12], .win [], .win [some 1, some 3],
  .win [some 14], .win [some 1], .win [some 1]]

/-- On 16 notes. -/
def cert16 : List Op := [
  .loc 15, .pre 15, .loc 13, .pre 13, .suc 1, .suc 15, .win [], .suc 13, .loc 3, .pre 3, .suc 15,
  .win [], .suc 2, .win [some 15, none, some 3, none, some 15], .win [some 15, some 1, some 5],
  .suc 15, .win [], .win [some 15, some 1, some 3], .pre 3, .win [some 3, some 1, some 3],
  .win [some 15, some 1, some 3], .win [some 15, some 13], .suc 1, .suc 13, .loc 3, .suc 3, .pre 3,
  .suc 15, .win [], .suc 12, .win [some 15, none, some 13],
  .win [some 15, some 11, some 13, some 11], .win [some 13, some 9], .suc 4, .suc 2,
  .win [some 15, some 1, some 3, some 7], .pre 3, .suc 15, .win [], .suc 12,
  .win [some 15, none, some 13], .win [some 15, some 11, some 13, some 11], .win [some 13, some 9],
  .loc 5, .pre 5, .suc 15, .win [], .suc 12, .win [some 15, none, some 13],
  .win [some 15, some 11, some 13, some 11], .win [some 13, some 9], .suc 2, .suc 2, .suc 2, .pre 3,
  .loc 5, .pre 5, .suc 5, .suc 3, .win [none, some 2], .loc 7, .pre 4, .pre 7, .suc 3,
  .win [some 3, some 5, some 7, some 5], .pre 4, .suc 2, .suc 2, .suc 2, .suc 2, .loc 5, .suc 5,
  .suc 3, .win [some 15, some 1, some 3, some 5], .win [some 15, some 1, some 3, some 5], .suc 2,
  .suc 2, .suc 15, .win [], .suc 13, .loc 3, .pre 3, .loc 11, .suc 11, .loc 5, .pre 5, .loc 2,
  .suc 2, .suc 2, .suc 2, .win [some 15, none, some 3], .win [some 15, some 1, some 5],
  .win [some 15, some 1, some 5], .pre 5, .suc 3, .suc 2, .win [some 15, some 1, some 5],
  .win [some 15, some 1, some 5], .win [some 15, some 11, some 13, some 11],
  .win [some 13, some 11], .pre 11, .win [some 15, some 11, some 13, some 11],
  .win [some 13, some 11], .win [some 15, some 1, some 3, some 1], .win [some 15, some 1, some 3],
  .pre 3, .win [some 3, some 1, some 3], .win [some 15, some 1, some 3], .loc 11, .pre 14, .pre 11,
  .suc 11, .loc 3, .pre 3, .suc 15, .win [], .suc 2, .win [some 15, none, some 3, none, some 15],
  .win [some 15, some 1, some 5], .suc 15, .win [], .win [some 15, some 1, some 3], .pre 3,
  .win [some 3, some 1, some 3], .win [some 15, some 1, some 3], .pre 14,
  .win [some 15, some 13, some 11], .pre 14, .pre 13, .suc 15, .loc 11, .pre 11, .suc 13,
  .win [some 15], .win [some 15, some 13, some 11], .win [some 15, some 13], .pre 14,
  .win [some 13, some 15, some 1, some 13], .win [some 13, some 11, some 13],
  .win [some 15, some 13], .win [some 15], .win [some 15], .loc 1, .pre 1, .loc 15, .pre 15,
  .win [some 15, some 1, some 3, some 1], .win [some 15], .pre 15, .suc 3, .loc 13, .pre 13,
  .suc 15, .win [], .suc 1, .suc 13, .suc 15, .win [], .suc 12,
  .win [some 1, some 15, none, some 13, none, some 15], .win [some 15, some 11, some 13, some 11],
  .win [some 13, some 9], .suc 15, .win [], .pre 13, .pre 14, .win [some 15],
  .win [some 13, some 11, some 13], .win [some 15, some 13], .win [], .win [some 1, some 3],
  .win [some 15], .win [some 1], .win [some 1]]

end Backbite.OneThree
