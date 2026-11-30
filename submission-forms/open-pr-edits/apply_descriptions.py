"""Apply the reviewed Markdown to existing pull requests using the caller's gh account."""
import argparse
import hashlib
import json
import subprocess
import sys

UPSTREAM = "Okidoki9903/unsolved-science"
FORK = "aghilliotti/unsolved-science"
REVIEWED_FILES = "92c83310c67c737d9167a941ad06f217de563b4b"
# Pull request number -> (reviewed head commit, digest of original description).
REVIEWED = {
    1126: ('946fbdcbc400cb983c2c019f756c96966f3bf3c4', 'b3a5d7014fedf035f51fa35bdcd0accf12b29d33b6319db55a560dfd479cc7b1'),
    1258: ('8ace6dc57e48a949d084d4ccaa7f1aeb56522993', '5ee61fbf4caa621346effe22e30621b22097940a42ce7e4b1cf7f9d44abfc4a9'),
    1123: ('e10371755639638d09f1c1d637d5b498444ec5c2', '9c5008ff4e472f3cb945ed1e23a3e5d6d60e3398df0b7e402a24d9211821e8a0'),
    741: ('15503ad7a4d719bb910af20a0c2d06f13cee8985', '0e8d7e58f37f1c0e19eb032a0a9ccb2319f0bd664f37b308c3ec31a8f80c7a58'),
    772: ('f208e329c9d86c139f33b840474157a786a96ae8', 'cc9a01d8ff4c423384ad26e356aebdf9e9c714c4492098c25e72273d5b555fde'),
    775: ('f78b191ce4cb5cff369ceeb86896e631dc67f405', '00e9f0f4231de973b8037b6bf11d3aabcf708cadd2d9b325a625a13f7e8b27f2'),
    823: ('5c27f53c6e72823eddc912023791748475c2df67', '9f9453a7f41b150ea1e882b0ee6f93c83ff3cc99d01a1a34d0e84e6317661bb8'),
    987: ('219ee2f1e60abbe1356dfda11af1518169cdbb2c', '26eb245327967babd655b2c5bb91e0b2798eac92c2730445d37e26e28206e0a0'),
    635: ('fc1c63c92b1bbf5d3ccb3a4ee2a7330f560d982b', '28f1751f8f62404f92f8a60b17ac9abfc081de5beba0db071123ed7435c2957d'),
    638: ('8bc67e75959e0ea61ea376fca1f4bd88ae818a0d', 'e14c6522b81896329e5ae4d10f89b4866f2dced9acaeb375b9cb4990f3801a13'),
    640: ('233a94e7755be0d60ee888ffcb76de749644f147', 'b5aca67018823127138552bdb8bee9b7f5c00020f36584c76450a3636ea58153'),
}


def api(path, *, payload=None, raw=False):
    args = ["gh", "api", path]
    if raw:
        args.extend(["-H", "Accept: application/vnd.github.raw+json"])
    if payload is not None:
        args.extend(["--method", "PATCH", "--input", "-"])
    response = subprocess.run(args, input=json.dumps(payload) if payload else None,
                              text=True, capture_output=True)
    if response.returncode:
        raise RuntimeError(response.stderr.strip() or response.stdout.strip())
    return response.stdout if raw else json.loads(response.stdout)


def canonical(body):
    return (body or "").replace("\r\n", "\n").rstrip()


def sha(body):
    return hashlib.sha256(canonical(body).encode("utf-8")).hexdigest()


def read_replacement(number):
    path = f"repos/{FORK}/contents/submission-forms/open-pr-edits/PR-{number}.md?ref={REVIEWED_FILES}"
    text = api(path, raw=True)
    prefix, begin, remainder = text.partition("\n~~~~markdown\n")
    body, end, trailing = remainder.rpartition("\n~~~~")
    if not begin or not end or trailing.strip() or "@aghilliotti" not in body:
        raise ValueError(f"Invalid Markdown copy block for #{number}")
    return body + "\n"


def process(number, head, original_digest, apply):
    route = f"repos/{UPSTREAM}/pulls/{number}"
    replacement = read_replacement(number)
    pr = api(route)
    if pr["user"]["login"] != "aghilliotti" or pr["state"] != "open":
        return "skipped (author or state changed)"
    if canonical(pr["body"]) == canonical(replacement):
        return "already correct"
    if pr["head"]["sha"] != head or sha(pr["body"]) != original_digest:
        return "skipped (head or description changed since review)"
    if not apply:
        return "ready to update"
    api(route, payload={"body": replacement})
    if canonical(api(route)["body"]) != canonical(replacement):
        raise RuntimeError(f"GitHub read-back differed for #{number}")
    return "updated and verified"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="write the reviewed descriptions")
    args = parser.parse_args()
    if args.apply and api("user")["login"].casefold() != "aghilliotti":
        raise RuntimeError("Use the GitHub CLI account that owns these pull requests.")
    for number, (head, original_digest) in REVIEWED.items():
        print(f"#{number} {process(number, head, original_digest, args.apply)}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
